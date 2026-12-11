"""Run 1407: the inside vectors of the web, by name. An atlas run: exact whole numbers, one round.
Run from the repo root:  .venv/bin/python sims/run1407/run.py   (writes sims/run1407/results.json)

PUT IN: E8 and the tower's node order (tower/e8.py); the closing node ninth, the tenth node on it; the
coordinates of Physics/Billiard/Ten: a web vector is (E8 part x, level, frame), square = x.x - 2 level frame;
a place = a root at level one; names and labels of notes/ATLAS.md as coded in tower/standard_model.py
and tower/charges.py, read on the E8 part so that they add; the half-steps F, G and the day's vector T
of run 1404. No gates, no lattice of space, no measurements."""
import sys, os, json, math, time
from collections import Counter, defaultdict
from fractions import Fraction as Fr
import numpy as np
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
from tower import e8, stack, standard_model as sm, charges  # noqa: E402

t0 = time.time()
OUT = {}
C8 = np.array(e8.CARTAN, dtype=np.int64)
ROOTS = np.array(e8.ROOTS, dtype=np.int64)
TH = e8.THETA
C10 = stack.C10
ZERO = (0,) * 8


def hh(X):
    X = np.atleast_2d(np.array(X, dtype=np.int64))
    return np.einsum('ij,jk,ik->i', X, C8, X) // 2


def h1(x):
    return int(hh(x)[0])


def pr(a, b):
    return int(np.array(a, dtype=np.int64) @ C8 @ np.array(b, dtype=np.int64))


def sigma3(k):
    return sum(d ** 3 for d in range(1, k + 1) if k % d == 0)


def r(k):
    if k < 0:
        return 0
    return 1 if k == 0 else 240 * sigma3(k)


# ---------------------------------------------------------------- E8's whole vectors to half-square K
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
    msk = ~np.isin(kk, allk)
    front = c[msk]
    allv = np.concatenate([allv, front])
    allk = np.concatenate([allk, kk[msk]])
H = hh(allv)
S = {k: allv[H == k] for k in range(K + 1)}
SC = {k: S[k] @ C8 for k in range(K + 1)}
assert all(len(S[k]) == r(k) for k in range(K + 1))
OUT['e8_counts_by_half_square'] = {k: len(S[k]) for k in range(K + 1)}
print('E8 listed', round(time.time() - t0, 1))


# ---------------------------------------------------------------- web vectors
def sq(v):
    x, L, n = v
    return 2 * h1(x) - 2 * L * n


def wpair(v, w):
    return pr(v[0], w[0]) - (v[1] * w[2] + w[1] * v[2])


def to10(v):
    x, L, n = v
    c9 = n + L
    return tuple(int(x[i]) + c9 * TH[i] for i in range(8)) + (c9, L)


def from10(t):
    return (tuple(int(t[i] - t[8] * TH[i]) for i in range(8)), int(t[9]), int(t[8] - t[9]))


def form10(a, b=None):
    return stack.form(C10, a, b)


def kind_of(v):
    s = sq(v)
    return 'beside' if s > 0 else ('light line' if s == 0 else 'inside')


def place(x):
    return (tuple(int(c) for c in x), 1, h1(x) - 1)


# the coordinates against the ten-node table, on random vectors
rng = np.random.default_rng(7)
ok = True
for _ in range(500):
    v = (tuple(int(c) for c in rng.integers(-3, 4, 8)), int(rng.integers(-3, 4)), int(rng.integers(-3, 4)))
    w = (tuple(int(c) for c in rng.integers(-3, 4, 8)), int(rng.integers(-3, 4)), int(rng.integers(-3, 4)))
    ok &= form10(to10(v)) == sq(v) and form10(to10(v), to10(w)) == wpair(v, w) and from10(to10(v)) == v
OUT['coordinates_agree_with_ten_node_table'] = bool(ok)
assert ok

OVERFLOW = []


def count_y(hn, x, target):
    """E8 vectors y of half-square hn with y.x = target."""
    if hn < 0:
        return 0
    if target * target > 4 * hn * h1(x):      # Cauchy and Schwarz inside E8: no such y
        return 0
    if hn > K:
        if not any(x):
            return r(hn) if target == 0 else 0
        OVERFLOW.append((hn, tuple(x), target))
        return 0
    return int((SC[hn] @ np.array(x, dtype=np.int64) == target).sum())


def roots_pairing(v, c):
    """All roots a = (y, l, k) with a.v = c, for an INSIDE v; a Counter by (l, k).
    Bound: a = t v + w, w at right angles to v, w.w = 2 + c^2/(2m); the frame step and the level step
    cut off at right angles to v have squares L^2/(2m) and n^2/(2m)."""
    x, L, n = v
    m = -sq(v) // 2
    assert m >= 1
    t = Fr(c, -2 * m)
    w2 = 2 + Fr(c * c, 2 * m)
    bl = math.sqrt(float(w2) * L * L / (2 * m)) + 1e-9
    bk = math.sqrt(float(w2) * n * n / (2 * m)) + 1e-9
    out = Counter()
    for l in range(math.ceil(float(t * L) - bl), math.floor(float(t * L) + bl) + 1):
        for k in range(math.ceil(float(t * n) - bk), math.floor(float(t * n) + bk) + 1):
            hn = 1 + l * k
            if hn > K and c == -m and 0 <= 1 + (L - l) * (n - k) <= K:
                # count the partner b = v - a instead (the same number): b.v = -m too
                cnt = count_y(1 + (L - l) * (n - k), x, c + (L - l) * n + (n - k) * L)
            else:
                cnt = count_y(hn, x, c + l * n + k * L)
            if cnt:
                out[(l, k)] += cnt
    return out


def two_root_ways(v):
    """Unordered pairs of roots adding to an inside v, by the two levels."""
    x, L, n = v
    m = -sq(v) // 2
    byl = Counter()
    for (l, k), cnt in roots_pairing(v, -m).items():
        byl[l] += cnt
    res = {}
    for l, cnt in sorted(byl.items()):
        l2 = L - l
        if l > l2:
            continue
        res['%d+%d' % (l, l2)] = cnt // 2 if l == l2 else cnt
        if l != l2:
            assert byl[l2] == cnt or OVERFLOW, (v, dict(byl), dict(roots_pairing(v, -m)))
    return res


def split_ways(v, l):
    """Ordered ways v = a + b with a a root at level l and b a root at level L - l; finite when
    l = 0 (a a stack root) or when both levels are above nought. Works for any v."""
    x, L, n = v
    xa = np.array(x, dtype=np.int64)
    hx = h1(x)
    tot = 0
    if l == 0:
        # a = (alpha, 0, k), b = (x - alpha, L, n - k): h(x - alpha) = 1 + L (n - k)
        hb = hx - (ROOTS @ C8 @ xa) + 1
        for hbv in hb:
            num = int(hbv) - 1
            if L == 0:
                tot += 1 if num == 0 else 0     # then every k: endless; not used
            elif num % L == 0:
                tot += 1
        return tot
    l2 = L - l
    assert l >= 1 and l2 >= 1
    k = 0 if l > 1 else -1
    while True:
        hy = 1 + l * k
        hb = 1 + l2 * (n - k)
        if hb < 0:
            break
        if hy > K:
            if hb <= K:
                # count from b's side
                tot += int(((hx - (SC[hb] @ xa) + hb) == hy).sum())
            else:
                OVERFLOW.append(('split', v, l, k))
        elif hy >= 0:
            tot += int(((hx - (SC[hy] @ xa) + hy) == hb).sum())
        k += 1
    return tot


# ---------------------------------------------------------------- names and labels
D = sm.build()
ROWS = D['rows']
assert all(ROWS[i]['i'] == i for i in range(240))
THREE = [(1, 0, 0), (1, 1, 0), (1, 1, 1)]
FOURTH = (-3, -2, -1)


def kind(i):
    rr = ROWS[i]
    g = rr['g']
    if g == 'carriers':
        return "colour's six" if rr['name'].startswith('colour') else 'the weak pair'
    if g == 'leptoquark':
        return 'leptoquark-shaped twelve (slab 4)'
    if g == 'slab5':
        return 'matter-like twenty (slab 5)'
    if g == 'weakpair':
        return 'Higgs-shaped'
    if g == 'coltrip':
        return 'triplets of the tens'
    if g == 'nocharge':
        return 'carriers between copies'
    c = D['COPY'][e8.ROOTS[i]]
    if c in THREE:
        return 'the three copies'
    if c == FOURTH:
        return 'the fourth copy'
    if tuple(-a for a in c) in THREE:
        return 'mirrors of the three copies'
    return 'mirror of the fourth copy'


KINDS = ["colour's six", 'the weak pair', 'leptoquark-shaped twelve (slab 4)', 'matter-like twenty (slab 5)',
         'the three copies', 'the fourth copy', 'mirrors of the three copies', 'mirror of the fourth copy',
         'Higgs-shaped', 'triplets of the tens', 'carriers between copies']
KIND = [kind(i) for i in range(240)]
assert Counter(KIND) == Counter({"colour's six": 6, 'the weak pair': 2, 'leptoquark-shaped twelve (slab 4)': 12,
                                 'matter-like twenty (slab 5)': 20, 'the three copies': 48, 'the fourth copy': 16,
                                 'mirrors of the three copies': 48, 'mirror of the fourth copy': 16,
                                 'Higgs-shaped': 24, 'triplets of the tens': 36, 'carriers between copies': 12})


def fs(f):
    f = Fr(f)
    return str(f.numerator) if f.denominator == 1 else '%d/%d' % (f.numerator, f.denominator)


def labels(x):
    c1, c3 = charges.colour(x)
    return {'charge': fs(charges.electric(x)), 'colour': [int(c1), int(c3)], 'weak': fs(charges.weak(x)),
            'hypercharge': fs(charges.hyper_A(x)), 'copy': [int(x[5]), int(x[6]), int(x[7])], 'hub': int(x[3])}


def lab_s(x):
    L = labels(x)
    return 'charge %s, colour (%d,%d), weak %s, hypercharge %s, copy (%d,%d,%d)' % (
        L['charge'], L['colour'][0], L['colour'][1], L['weak'], L['hypercharge'], *L['copy'])


# the labels as coded agree with the atlas table's own columns
okl = True
for i in range(240):
    x = e8.ROOTS[i]
    L = labels(x)
    okl &= (L['charge'] == ROWS[i]['Q'] and L['weak'] == ROWS[i]['T3'] and L['hypercharge'] == ROWS[i]['Y']
            and L['colour'] == ROWS[i]['c'] and L['hub'] == ROWS[i]['hub'])
OUT['labels_agree_with_atlas_table'] = bool(okl)
OUT['labels_of_top_root_all_nought_on_forces'] = lab_s(TH)


def find(mem, cp, col=None, ck='sixteen'):
    hits = [i for i in range(240) if ROWS[i]['mem'] == mem and ROWS[i]['cp'] == list(cp) and ROWS[i]['ck'] == ck
            and (col is None or ROWS[i]['col'] == col)]
    assert len(hits) == 1, (mem, cp, col, hits)
    return hits[0]


def first(k):
    return KIND.index(k)


C1 = (1, 0, 0)
NAMED = {
    'up quark, first colour, copy 1': find('u', C1, 'first colour'),
    'up quark, second colour, copy 1': find('u', C1, 'second colour'),
    'down quark, first colour, copy 1': find('d', C1, 'first colour'),
    'down quark, third colour, copy 1': find('d', C1, 'third colour'),
    'electron, copy 1': find('e', C1),
    'neutrino, copy 1': find('nu', C1),
    "electron's conjugate, copy 1": find('e^c', C1),
    "neutrino's conjugate, copy 1 (node 6)": find('nu^c', C1),
    'a colour carrier (node 1)': e8.INDEX[e8.node(0)],
    'the weak carrier (node 2)': e8.INDEX[e8.node(1)],
    'a leptoquark-shaped root (node 4)': e8.INDEX[e8.node(3)],
    'the colourless charged root of slab 5 (node 5)': e8.INDEX[e8.node(4)],
    'a Higgs-shaped root': first('Higgs-shaped'),
    'a triplet root of a ten': first('triplets of the tens'),
    'a carrier between copies (node 7)': e8.INDEX[e8.node(6)],
    'electron, copy 2': find('e', (1, 1, 0)),
    'up quark, first colour, copy 2': find('u', (1, 1, 0), 'first colour'),
}
OUT['named_roots'] = {nm: {'root': list(e8.ROOTS[i]), 'kind': KIND[i], 'labels': labels(e8.ROOTS[i])}
                      for nm, i in NAMED.items()}


def R(nm):
    return e8.ROOTS[NAMED[nm]]


def vadd(*xs):
    return tuple(int(sum(c)) for c in zip(*xs))


def vneg(x):
    return tuple(-int(c) for c in x)


TABLES = []


def tb(i, title, says, cols, rows):
    TABLES.append({'id': i, 'title': title, 'says': says, 'columns': cols, 'rows': rows})


# ================================================================ 1. the smallest inside vectors
def reps(hv, nmax=4, seed=0):
    """A few E8 parts of half-square hv: the first, plus random ones (to see whether the counts differ)."""
    if hv == 0:
        return [ZERO]
    arr = S[hv]
    g = np.random.default_rng(100 + hv + seed)
    pick = [0] + list(g.integers(0, len(arr), nmax - 1))
    out = [tuple(int(c) for c in arr[j]) for j in pick]
    if hv == 4:
        out.append(tuple(2 * c for c in e8.ROOTS[0]))
    return out


def gcd_of(v):
    t = to10(v)
    g = 0
    for c in t:
        g = math.gcd(g, abs(c))
    return g


def right_angle_roots(v):
    return sum(roots_pairing(v, 0).values())


def plus_one(v):
    """Roots pairing to plus one with v; None where the list of E8 (to half-square K) is too short to count them."""
    n0 = len(OVERFLOW)
    c = sum(roots_pairing(v, 1).values())
    if len(OVERFLOW) > n0:
        del OVERFLOW[n0:]
        return None
    return c


inside_list = []
sig_seen = defaultdict(list)
for L in (1, 2, 3):
    for n in range(1, 7):
        p = L * n
        if p > 6 or (L > 1 and n > 3):
            continue
        for hv in range(0, p):
            for x in reps(hv):
                v = (x, L, n)
                ways = two_root_ways(v)
                sig = (L, n, hv, json.dumps(ways, sort_keys=True), gcd_of(v))
                sig_seen[(L, n, hv)].append(sig)
                if sig in [s for s in sig_seen[(L, n, hv)][:-1]]:
                    continue
                inside_list.append({'level': L, 'frame': n, 'half_square_of_E8_part': hv, 'E8_part_example': list(x),
                                    'how_many_such_E8_parts': r(hv), 'square': sq(v),
                                    'whole_multiple': gcd_of(v), 'pairs_of_roots_by_levels': ways,
                                    'pairs_of_roots_total': sum(ways.values()),
                                    'roots_at_right_angles': right_angle_roots(v),
                                    'roots_pairing_plus_one': plus_one(v)})
OUT['inside_small'] = inside_list
OUT['inside_small_kinds_per_cell'] = {'%d,%d,%d' % k: len(set(v)) for k, v in sig_seen.items()}
print('inside list', len(inside_list), round(time.time() - t0, 1), 'overflow', len(OVERFLOW))

# squares that occur
sqs = sorted({e['square'] for e in inside_list}, reverse=True)
OUT['squares_that_occur_in_the_list'] = sqs

# level one: every x; 240 ways; all of one square alike under the shifts
lvl1 = []
for mm in (1, 2, 3):
    for hv in (0, 1, 2, 3, 4):
        for x in reps(hv, 3):
            v = (x, 1, hv + mm)
            w = two_root_ways(v)
            lvl1.append((mm, hv, w == {'0+1': 240}))
OUT['P1_level_one_always_240_stack_root_plus_place_only'] = all(a[2] for a in lvl1)
OUT['P1_cases'] = len(lvl1)

# kinds under the shifts: classes of E8 modulo L, by half-square modulo L and by the least half-square in the class
shift_kinds = {}
for L in (2, 3):
    def ck(X):
        k = np.zeros(len(X), dtype=np.int64)
        for j in range(8):
            k = k * L + (X[:, j] % L)
        return k
    least = {}
    for hv in range(0, K + 1):
        for key in np.unique(ck(S[hv])):
            least.setdefault(int(key), hv)
    assert len(least) == L ** 8
    cnt = Counter((hv % L, hv) for hv in least.values())
    shift_kinds[L] = [{'half_square_mod_level': a, 'least_half_square_in_class': b, 'classes': c}
                      for (a, b), c in sorted(cnt.items())]
OUT['kinds_under_shifts'] = shift_kinds

# three roots
# (a) endless: (0,1,n) = the tenth node's root + (alpha at frame j) + (-alpha at frame n + 1 - j), every j
al = e8.ROOTS[0]
fam_ok = all(sq((al, 0, j)) == 2 and sq((vneg(al), 0, 3 - j)) == 2 and sq((ZERO, 1, -1)) == 2 for j in range(-50, 51))
OUT['three_roots_endless_example'] = {'vector': '(0, 1, 2)', 'family': 'the nought place + (a root at frame j) + (its opposite at frame 3 - j), every whole j',
                                      'checked_j': '-50..50', 'ok': bool(fam_ok)}


# (b) three places adding to a level-three vector (finite)
def three_places(x, n):
    xa = np.array(x, dtype=np.int64)
    tot = n + 3
    res = {}
    for a in range(0, tot + 1):
        for b in range(a, tot + 1):
            c = tot - a - b
            if c < b:
                continue
            if c > K + 3:
                continue
            cnt = 0
            for y1 in S[a]:
                z = xa - y1
                hz = int(z @ C8 @ z) // 2
                cnt += int(((hz - (SC[b] @ z) + b) == c).sum())
            if cnt:
                perms = len(set([(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)]))
                res['%d,%d,%d' % (a - 1, b - 1, c - 1)] = cnt * perms
    return res


s2 = tuple(int(c) for c in S[2][0])
three = []
for x, n, nm in ((ZERO, 1, '(0, 3, 1)'), (al, 1, '(a root, 3, 1)'), (s2, 1, '(a square-4 vector, 3, 1)'),
                 (ZERO, 2, '(0, 3, 2)')):
    v = (x, 3, n)
    res = three_places(x, n)
    three.append({'vector': nm, 'square': sq(v), 'ordered_triples_of_places_by_their_frames': res,
                  'ordered_total': sum(res.values())})
OUT['three_places'] = three
print('three places', round(time.time() - t0, 1))

# ================================================================ 2. by name
# 2a. the square of (stack root alpha at frame k) + (place of y) is 4 + 2 alpha.y - 2k: on the ten-node table
ok2 = True
PL = [ZERO] + [tuple(int(c) for c in y) for y in S[1]] + [tuple(int(c) for c in y) for y in S[2][:200]]
for i in range(0, 240):
    a = e8.ROOTS[i]
    for y in (PL if i % 16 == 0 else PL[:60]):
        p = pr(a, y)
        for k in range(-1, 7):
            s10 = form10(tuple(u + w for u, w in zip(to10((a, 0, k)), to10(place(y)))))
            ok2 &= (s10 == 4 + 2 * p - 2 * k) and (wpair((a, 0, k), place(y)) == p - k)
OUT['P2_square_is_4_plus_2p_minus_2k'] = bool(ok2)

# 2b. what each name sees: pairing with the 240 places of roots and the 2160 places of square 4
G1 = ROOTS @ C8 @ ROOTS.T
G2 = ROOTS @ C8 @ S[2].T
G3 = ROOTS @ C8 @ S[3].T
d1 = {tuple(sorted(Counter(G1[i].tolist()).items())) for i in range(240)}
d2 = {tuple(sorted(Counter(G2[i].tolist()).items())) for i in range(240)}
d3 = {tuple(sorted(Counter(G3[i].tolist()).items())) for i in range(240)}
OUT['every_name_sees_the_same_pairings'] = {
    'with_the_240_places_of_roots': [list(a) for a in d1], 'with_the_2160_places_of_square_4': [list(a) for a in d2],
    'with_the_6720_places_of_square_6': [list(a) for a in d3], 'one_list_for_all_240_names': len(d1) == len(d2) == len(d3) == 1}

# for each kind: the inside vectors a member makes with the nought place and with the 240 nearest places,
# the stack root standing at frame 3
kind_rows = []
for kd in KINDS:
    mem = [i for i in range(240) if KIND[i] == kd]
    sigs = set()
    for i in mem:
        a = e8.ROOTS[i]
        c = Counter()
        for y in [ZERO] + [tuple(int(t) for t in yy) for yy in S[1]]:
            v = (vadd(a, y), 1, 3 + h1(y) - 1)
            c[sq(v)] += 1
        sigs.add(tuple(sorted(c.items())))
    assert len(sigs) == 1
    sg = dict(next(iter(sigs)))
    i0 = mem[0]
    kind_rows.append([kd, len(mem), lab_s(e8.ROOTS[i0]), sg.get(-2, 0), sg.get(-4, 0), sg.get(-6, 0),
                      sg.get(0, 0), sg.get(2, 0)])
tb('by_kind', 'Each kind of stack root, standing at frame 3, added to the nought place and to the 240 places of roots',
   'For every kind the 241 sums fall into the same squares in the same numbers: the square does not see the kind.',
   ['kind of the stack root', 'roots a frame', 'labels of the first of the kind', 'sums of square -2', 'square -4',
    'square -6', 'square 0 (light line)', 'square 2 (a root)'], kind_rows)

# 2c. named examples
PLACES_NAMED = [('the nought place', ZERO)]
ex_rows = []
ex_data = []
STACK_NAMES = ['up quark, first colour, copy 1', 'down quark, first colour, copy 1', 'electron, copy 1',
               'neutrino, copy 1', "electron's conjugate, copy 1", "neutrino's conjugate, copy 1 (node 6)",
               'a colour carrier (node 1)', 'the weak carrier (node 2)', 'a Higgs-shaped root',
               'a carrier between copies (node 7)']
for nm in STACK_NAMES:
    a = R(nm)
    plist = [('the nought place', ZERO), ('the place of its opposite', vneg(a)), ('its own place', a),
             ('the place of the up quark, second colour, copy 1', R('up quark, second colour, copy 1')),
             ('the place of the electron, copy 1', R('electron, copy 1')),
             ("the place of the electron's conjugate, copy 1", R("electron's conjugate, copy 1"))]
    for pn, y in plist:
        p = pr(a, y)
        x = vadd(a, y)
        kmin = p + 3
        v = (x, 1, kmin + h1(y) - 1)
        assert sq(v) == -2
        row = {'stack_root': nm, 'place': pn, 'pairing_of_the_two_E8_parts': p, 'E8_part_of_sum': list(x),
               'half_square_of_sum_E8_part': h1(x), 'labels_of_sum': labels(x),
               'least_frame_of_the_stack_root_for_the_sum_to_be_inside': kmin,
               'the_sum_then': '(x, 1, %d)' % v[2], 'square_then': -2,
               'square_with_the_stack_root_at_frame_k': '%d - 2k' % (4 + 2 * p)}
        ex_data.append(row)
        ex_rows.append([nm, pn, p, h1(x), lab_s(x), kmin, '%d - 2k' % (4 + 2 * p)])
OUT['named_sums'] = ex_data
tb('named_sums', 'A named stack root at frame k plus a named place: the sum',
   'The labels of the sum are the labels of the two added; the square is 4 plus twice the pairing of the two E8 parts less 2k, whatever the names.',
   ['stack root', 'place', 'pairing', 'half-square of the sum\'s E8 part', 'labels of the sum',
    'least frame k of the stack root for the sum to be inside', 'square at frame k'], ex_rows)


# 2d. the labels that the E8 parts of a given half-square carry (so: that inside vectors of level one carry)
def label_census(hv):
    X = S[hv]
    q3 = 3 * X[:, 1] - 4 * X[:, 3] + 3 * X[:, 4]           # three times the charge
    c1 = X @ C8[0]
    c3 = X @ C8[2]
    w2 = 2 * X[:, 1] - X[:, 3]                            # twice weak
    y6 = 6 * X[:, 4] - 5 * X[:, 3]                        # six times hypercharge
    noforce = (c1 == 0) & (c3 == 0) & (w2 == 0) & (y6 == 0)
    colourless = (c1 == 0) & (c3 == 0)
    cq = Counter(q3.tolist())
    return {'half_square': hv, 'vectors': int(len(X)),
            'by_charge': {fs(Fr(a, 3)): int(b) for a, b in sorted(cq.items())},
            'greatest_charge': fs(Fr(int(q3.max()), 3)),
            'colourless': int(colourless.sum()),
            'greatest_charge_among_colourless': fs(Fr(int(q3[colourless].max()), 3)),
            'no_colour_weak_or_hypercharge (the room\'s own)': int(noforce.sum()),
            'no_charge': int((q3 == 0).sum()),
            'no_label_at_all': int((np.abs(X).sum(axis=1) == 0).sum())}


OUT['labels_by_half_square'] = [label_census(hv) for hv in range(0, 5)]
tb('labels_by_half_square', 'The labels carried by E8 parts of each half-square h',
   'At level one the inside vector of square -2m with such an E8 part sits at frame h + m, the light-line vector at frame h, the root (the place) at frame h - 1.',
   ['half-square h', 'vectors', 'greatest charge', 'colourless', 'greatest charge among the colourless',
    'with no colour, weak or hypercharge', 'with no charge', 'with no label at all'],
   [[c['half_square'], c['vectors'], c['greatest_charge'], c['colourless'], c['greatest_charge_among_colourless'],
     c["no_colour_weak_or_hypercharge (the room's own)"], c['no_charge'], c['no_label_at_all']]
    for c in OUT['labels_by_half_square']])

# the least half-square at which each charge first shows (so the least frame for an inside vector of level one)
first_at = {}
for hv in range(0, 6):
    X = S[hv]
    q3 = 3 * X[:, 1] - 4 * X[:, 3] + 3 * X[:, 4]
    for a in sorted(set(np.abs(q3).tolist())):
        first_at.setdefault(a, hv)
OUT['least_half_square_for_each_size_of_charge'] = {fs(Fr(a, 3)): hv for a, hv in sorted(first_at.items())}

# ================================================================ 3. the light line by name
light = []
for (x, L, n, nm) in [(ZERO, 0, 1, 'one frame on, (0, 0, 1)'), (ZERO, 1, 0, 'one level on, (0, 1, 0)'),
                      (ZERO, 2, 0, '(0, 2, 0)'), (R('electron, copy 1'), 1, 1, '(electron, 1, 1)'),
                      (R('up quark, first colour, copy 1'), 1, 1, '(up quark, 1, 1)'),
                      (s2, 1, 2, '(a square-4 vector, 1, 2)'), (s2, 2, 1, '(a square-4 vector, 2, 1)'),
                      (tuple(2 * c for c in al), 2, 2, '(twice a root, 2, 2)'),
                      (tuple(int(c) for c in S[4][0]), 2, 2, '(a square-8 vector not twice a root, 2, 2)'),
                      (tuple(int(c) for c in S[3][0]), 3, 1, '(a square-6 vector, 3, 1)')]:
    v = (x, L, n)
    assert sq(v) == 0
    ent = {'vector': nm, 'level': L, 'frame': n, 'labels': labels(x), 'whole_multiple': gcd_of(v)}
    if L >= 1:
        ent['ordered ways as stack root + root of its own level'] = split_ways(v, 0)
    if L >= 2:
        ent['ordered ways as place + root one level down'] = split_ways(v, 1)
    light.append(ent)
OUT['light_line_examples'] = light
light_cells = []
for L in range(0, 4):
    for n in range(0, 4):
        if L == 0 and n == 0:
            continue
        p = L * n
        cen = label_census(p) if 0 <= p <= K else None
        light_cells.append([L, n, r(p), cen["no_colour_weak_or_hypercharge (the room's own)"] if cen else None,
                            cen['no_label_at_all'] if cen else None])
tb('light_cells', 'Light-line vectors at each level and frame',
   'The count is E8\'s count at half-square level times frame; only on the two edges (level nought or frame nought) is there a light-line vector with no label, and there it is the only one.',
   ['level', 'frame', 'light-line vectors', 'of them with no colour, weak or hypercharge', 'with no label at all'], light_cells)

# a thing and its opposite, as roots at levels l1, l2 and frames k1, k2: the sum is (0, l1 + l2, k1 + k2)
opp = []
for (l1, k1, l2, k2) in [(0, 0, 0, 1), (0, 2, 0, -5), (1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 0, 3), (1, 0, 1, 0), (2, 0, 0, 1),
                         (2, 0, 1, 0), (0, 1, 0, 1), (3, 0, 0, 2)]:
    a, b = (al, l1, k1), (vneg(al), l2, k2)
    assert sq(a) == 2 and sq(b) == 2
    v = (ZERO, l1 + l2, k1 + k2)
    opp.append(['(a, %d, %d) + (-a, %d, %d)' % (l1, k1, l2, k2), '(0, %d, %d)' % (v[1], v[2]), sq(v),
                kind_of(v) if any(v[1:]) else 'nought'])
tb('thing_and_opposite', 'A thing and its opposite, added (a root of E8 with E8 part a sits only where level times frame is nought)',
   'The sum has no E8 part and no label: on the stack it is a pure frame step; with one of the two lifted off the stack it is a pure level step, or it is inside.',
   ['the two', 'sum', 'square', 'kind'], opp)

# ================================================================ 4. the composites already named
u1, u2, u3 = (e8.ROOTS[find('u', C1, c)] for c in ('first colour', 'second colour', 'third colour'))
dq1, dq2, dq3 = (e8.ROOTS[find('d', C1, c)] for c in ('first colour', 'second colour', 'third colour'))
el, nu, ec, nuc = (e8.ROOTS[find(m_, C1)] for m_ in ('e', 'nu', 'e^c', 'nu^c'))
u_c2 = e8.ROOTS[find('u', (1, 1, 0), 'second colour')]
d_c3 = e8.ROOTS[find('d', (1, 1, 1), 'third colour')]
prot = vadd(u1, u2, dq3)
OUT['proton_triple_same_for_each_colour_choice'] = prot == vadd(u1, dq2, u3) == vadd(dq1, u2, u3)
neut = vadd(u1, dq2, dq3)
three_copies = vadd(u1, u_c2, d_c3)
# charge two at square 4: colourless, charge 2
q2 = [tuple(int(c) for c in y) for y in S[2] if charges.electric(tuple(int(c) for c in y)) == 2
      and charges.colour(tuple(int(c) for c in y)) == (0, 0)]
OUT['charge_two_square_four_colourless'] = len(q2)
COMPOSITES = [
    ('proton-shaped triple of copy 1 (up, up, down, one of each colour)', prot, [u1, u2, dq3]),
    ('neutron-shaped triple of copy 1 (up, down, down)', neut, [u1, dq2, dq3]),
    ('proton-shaped triple with the electron of copy 1', vadd(prot, el), [u1, u2, dq3, el]),
    ('neutron-shaped triple with the electron of copy 1', vadd(neut, el), [u1, dq2, dq3, el]),
    ('up, up, down taken from copies 1, 2, 3', three_copies, [u1, u_c2, d_c3]),
    ('up quark with the opposite of the down quark of the same colour, copy 1', vadd(u1, vneg(dq1)), [u1, vneg(dq1)]),
    ('up quark with the opposite of the down quark of another colour, copy 1', vadd(u1, vneg(dq2)), [u1, vneg(dq2)]),
    ('a charge-two vector of square 4 (two charge-one roots at right angles)', q2[0], None),
    ('the same root twice (the electron of copy 1, twice)', vadd(el, el), [el, el]),
    ('two electrons of copies 1 and 2', vadd(el, e8.ROOTS[find('e', (1, 1, 0))]), [el, e8.ROOTS[find('e', (1, 1, 0))]]),
    ('a root with its opposite', ZERO, [el, vneg(el)]),
]
comp = []
for nm, x, parts in COMPOSITES:
    hv = h1(x)
    ent = {'name': nm, 'E8_part': list(x), 'half_square': hv, 'square_as_a_vector_of_E8': 2 * hv, 'labels': labels(x),
           'is_a_root_of_E8': hv == 1}
    if parts:
        ent['pairings_among_its_parts'] = [pr(parts[i], parts[j]) for i in range(len(parts)) for j in range(i + 1, len(parts))]
        # all parts as stack things at frames adding to F: (x, 0, F): square 2h, never inside
        ent['all_parts_on_the_stack'] = {'vector': '(x, 0, sum of frames)', 'square': 2 * hv,
                                         'kind': 'nought' if hv == 0 else 'beside' if hv > 0 else ''}
        if hv == 0:
            ent['all_parts_on_the_stack']['kind'] = 'a pure frame step (light line), or nought'
        # j of the parts as places (each the place of a root: frame 0), the rest stack things with frames adding to F
        rowsj = []
        for j in range(1, len(parts) + 1):
            # square = 2h - 2 j F
            Froot = Fr(hv - 1, j)
            Flight = Fr(hv, j)
            rowsj.append({'parts_taken_as_places': j, 'vector': '(x, %d, F)' % j, 'square': '%d - %dF' % (2 * hv, 2 * j),
                          'a_root_at_F': fs(Froot) if Froot.denominator == 1 else None,
                          'on_the_light_line_at_F': fs(Flight) if Flight.denominator == 1 else None,
                          'inside_from_F': int(math.floor(Flight)) + 1})
        ent['with_parts_lifted_to_places'] = rowsj
    # where the E8 part sits at each level
    ent['by_level'] = [{'level': L, 'a_root_at_frame': (hv - 1) // L if (hv - 1) % L == 0 else None,
                        'light_line_at_frame': hv // L if hv % L == 0 else None,
                        'inside_from_frame': hv // L + 1, 'square_of_the_first_inside': 2 * hv - 2 * L * (hv // L + 1)}
                       for L in (1, 2, 3)]
    comp.append(ent)
OUT['composites'] = comp
OUT['proton_minus_neutron_is'] = {'vector': list(vadd(prot, vneg(neut))), 'is_root': e8.is_root(vadd(prot, vneg(neut))),
                                  'name': ROWS[e8.INDEX[vadd(prot, vneg(neut))]]['name'] if e8.is_root(vadd(prot, vneg(neut))) else None}
OUT['three_copies_triple_is'] = ROWS[e8.INDEX[three_copies]]['name'] if e8.is_root(three_copies) else None
# the proton-shaped vector's smallest inside forms: pairs of roots
pv = []
for (L, n) in [(1, 5), (2, 3), (3, 2), (1, 6), (5, 1)]:
    v = (prot, L, n)
    if sq(v) < 0:
        pv.append({'vector': '(proton-shaped, %d, %d)' % (L, n), 'square': sq(v), 'pairs_of_roots_by_levels': two_root_ways(v)})
OUT['proton_inside_forms'] = pv
print('composites', round(time.time() - t0, 1), 'overflow', len(OVERFLOW))

# ================================================================ 5. the nine mirrors, a day, the tenth
F_NODES = [8, 6, 4, 1, 2]
G9_NODES = [7, 5, 3, 0]
G10_NODES = [9, 7, 5, 3, 0]
T = (1, 0, 0, 3, 0, 2, 0, 1)


def mir(i, t):
    return stack.mirror(C10, i, t)


def half(nodes, t):
    for i in nodes:
        t = mir(i, t)
    return t


def Fh(t): return half(F_NODES, t)
def G9(t): return half(G9_NODES, t)
def G10(t): return half(G10_NODES, t)
def D9(t): return G9(Fh(t))
def D10(t): return G10(Fh(t))


def day(t):
    for _ in range(30):
        t = D9(t)
    return t


SAMPLE = [(ZERO, 1, 1), (ZERO, 1, 3), (el, 1, 2), (u1, 1, 4), (prot, 1, 5), (ZERO, 2, 1), (al, 2, 2), (s2, 2, 2),
          (ZERO, 3, 1), (s2, 3, 1), (prot, 2, 3)]
mv = True
dayok = True
for v in SAMPLE:
    t = to10(v)
    assert sq(v) < 0
    for i in range(9):
        w = from10(mir(i, t))
        mv &= (sq(w) == sq(v) and w[1] == v[1])
    for f in (Fh, G9, D9):
        w = from10(f(t))
        mv &= (sq(w) == sq(v) and w[1] == v[1])
    w = from10(day(t))
    x, L, n = v
    dayok &= w == (vadd(x, tuple(L * c for c in T)), L, n + pr(x, T) + 15 * L)
OUT['P6_nine_keep_square_and_level'] = bool(mv)
OUT['P6_day_is_x_plus_level_T'] = bool(dayok)
OUT['labels_of_T'] = labels(T)
OUT['T_square'] = pr(T, T)
# a level-one inside vector followed for a day: its frames above the bowl
trk = []
t = to10((el, 1, 3))
for k in range(31):
    x, L, n = from10(t)
    if k % 5 == 0:
        trk.append({'double_half_step': k, 'half_square_of_x': h1(x), 'frame': n, 'frames_above_its_place': n - (h1(x) - 1),
                    'charge_read_on_x': labels(x)['charge'], 'x_along_T': pr(x, T)})
    t = D9(t)
OUT['track_electron_1_3'] = trk


# fixed vectors of each move: the kept space, and whether it holds an inside vector
def matrix(f):
    cols = [f(tuple(1 if i == j else 0 for i in range(10))) for j in range(10)]
    return sp.Matrix(10, 10, lambda i, j: cols[j][i])


C10s = sp.Matrix(C10)
MOVES = [('mirror of node %d' % (i + 1) if i < 8 else ('mirror of the closing node' if i == 8 else 'the tenth mirror'),
          (lambda i: (lambda t: mir(i, t)))(i)) for i in range(10)]
MOVES += [('half-step F', Fh), ('half-step G (nine)', G9), ('double half-step (nine)', D9), ('a day (nine)', day),
          ('half-step G with the tenth', G10), ('double half-step, all ten', D10)]
fixed_rows = []
for nm, f in MOVES:
    M = matrix(f)
    ns = (M - sp.eye(10)).nullspace()
    dim = len(ns)
    neg = pos = nul = 0
    example = None
    if dim:
        Bm = sp.Matrix.hstack(*ns)
        Gm = Bm.T * C10s * Bm
        ev = np.linalg.eigvalsh(np.array(Gm.tolist(), dtype=float))
        neg = int((ev < -1e-9).sum())
        pos = int((ev > 1e-9).sum())
        nul = dim - neg - pos
        # an explicit whole inside vector kept, if any: search small whole combinations of a whole basis
        basis = []
        for col in ns:
            den = sp.ilcm(*[sp.Rational(c).q for c in col])
            basis.append([int(c * den) for c in col])
        best = None
        if neg:
            import itertools
            rng_c = range(-3, 4) if dim <= 4 else range(-1, 2)
            for cs in itertools.product(rng_c, repeat=dim):
                if not any(cs):
                    continue
                t_ = tuple(sum(cs[j] * basis[j][i] for j in range(dim)) for i in range(10))
                s_ = form10(t_)
                if s_ < 0 and t_[9] >= 0 and (best is None or (-s_, abs(t_[9]), sum(abs(c) for c in t_)) < best[0]):
                    best = ((-s_, abs(t_[9]), sum(abs(c) for c in t_)), t_, s_)
            if best:
                x, L, n = from10(best[1])
                assert f(best[1]) == best[1]
                example = {'E8_part': list(x), 'level': L, 'frame': n, 'square': best[2]}
    fixed_rows.append({'move': nm, 'directions_kept': dim, 'plus': pos, 'nought': nul, 'minus': neg,
                       'keeps_some_inside_vector': bool(neg), 'example': example})
OUT['fixed_by_moves'] = fixed_rows
tb('fixed_by_moves', 'What each move leaves where it is',
   'A move keeps some inside vector exactly when the space it keeps holds the minus direction.',
   ['move', 'directions kept', 'of them minus', 'keeps some inside vector', 'example (E8 part; level; frame; square)'],
   [[f_['move'], f_['directions_kept'], f_['minus'], 'yes' if f_['keeps_some_inside_vector'] else 'no',
     ('%s; %d; %d; %d' % (f_['example']['E8_part'], f_['example']['level'], f_['example']['frame'], f_['example']['square'])) if f_['example'] else '']
    for f_ in fixed_rows])

# level-one vectors kept by half-step F: x.theta = -1 and x at right angles to nodes 7, 5, 2, 3; frame free
cand = [tuple(int(c) for c in y) for hv in range(0, 4) for y in S[hv]]
fixF = [x for x in cand if Fh(to10((x, 1, 5))) == to10((x, 1, 5))]
OUT['level_one_kept_by_F'] = {'E8_parts_of_half_square_up_to_3_kept': len(fixF),
                              'by_half_square': dict(Counter(h1(x) for x in fixF)),
                              'rule_holds': set(fixF) == {x for x in cand if pr(x, TH) == -1 and all(pr(x, e8.node(j)) == 0 for j in (6, 4, 1, 2))},
                              'their_places_kept': sum(1 for x in fixF if Fh(to10(place(x))) == to10(place(x))),
                              'frame_does_not_matter': all(Fh(to10((x, 1, n))) == to10((x, 1, n)) for x in fixF for n in (h1(x) + 1, h1(x) + 4)) if fixF else None,
                              'examples': [{'x': list(x), 'half_square': h1(x), 'labels': labels(x)} for x in fixF[:3]]}
fixG = [x for x in cand if G9(to10((x, 1, 5))) == to10((x, 1, 5))]
OUT['level_one_kept_by_G'] = {'E8_parts_of_half_square_up_to_3_kept': len(fixG), 'by_half_square': dict(Counter(h1(x) for x in fixG))}

# the smallest inside vector and the ten nodes
N011 = to10((ZERO, 1, 1))
OUT['smallest_inside'] = {'ten_numbers': list(N011), 'is_stack_py_NEGVEC': N011 == stack.NEGVEC,
                          'pairing_with_each_node': [form10(N011, tuple(1 if i == j else 0 for i in range(10))) for j in range(10)],
                          'moved_by_mirrors_of_nodes': [j + 1 for j in range(10) if mir(j, N011) != N011]}

# the ten vectors each seen by one node alone (pairing -1 with that node, nought with the others)
Cinv = C10s.inv()
duals = []
for j in range(10):
    wv = tuple(int(-Cinv[i, j]) for i in range(10))
    assert all(form10(wv, tuple(1 if i == k else 0 for i in range(10))) == (-1 if k == j else 0) for k in range(10))
    x, L, n = from10(wv)
    s_ = form10(wv)
    ent = {'node': j + 1 if j < 8 else ('closing' if j == 8 else 'tenth'), 'E8_part': list(x), 'half_square_of_E8_part': h1(x),
           'level': L, 'frame': n, 'square': s_, 'kind': kind_of((x, L, n)), 'labels': labels(x)}
    if s_ < 0:
        ent['pairs_of_roots_by_levels'] = two_root_ways((x, L, n)) if h1(x) <= 40 and L * n <= 12 else 'not counted'
    duals.append(ent)
OUT['node_alone_vectors'] = duals
tb('node_alone', 'The ten vectors each seen by one node alone (pairing minus one with that node, nought with the other nine)',
   'Each is kept by nine of the ten mirrors. One is on the light line (the frame step); nine are inside.',
   ['node', 'level', 'frame', 'half-square of the E8 part', 'square', 'kind'],
   [[d_['node'], d_['level'], d_['frame'], d_['half_square_of_E8_part'], d_['square'], d_['kind']] for d_ in duals])
print('moves', round(time.time() - t0, 1), 'overflow', len(OVERFLOW))

# all ten as a step, on the smallest inside vectors
trk10 = []
for nm, v in (('(0, 1, 1)', (ZERO, 1, 1)), ('(electron, 1, 2)', (el, 1, 2)), ('(0, 2, 1)', (ZERO, 2, 1))):
    t = to10(v)
    row = []
    for k in range(31):
        x, L, n = from10(t)
        if k % 3 == 0:
            row.append({'double': k, 'level': L, 'frame': n, 'half_square_of_x': h1(x), 'square': 2 * h1(x) - 2 * L * n})
        t = D10(t)
    trk10.append({'vector': nm, 'track': row,
                  'stays_in_the_quarter_level_and_frame_above_nought': all(e_['level'] > 0 and e_['frame'] > 0 for e_ in row)})
OUT['all_ten_tracks'] = trk10
# the tenth mirror on inside vectors: swaps level and frame
OUT['tenth_swaps_level_and_frame_on_inside'] = all(from10(mir(9, to10(v))) == (v[0], v[2], v[1]) for v in SAMPLE)

# ================================================================ 6. counting
cnt_rows = []
for L in (1, 2):
    for n in range(1, 7):
        p = L * n
        cnt_rows.append([L, n] + [r(p - mm) for mm in range(1, 9)] + [sum(r(j) for j in range(0, p))])
tb('counts', 'Inside vectors of each square at levels one and two',
   'The count at square -2m is E8\'s count at half-square (level times frame less m); each column is the same list, started later.',
   ['level', 'frame', 'square -2', '-4', '-6', '-8', '-10', '-12', '-14', '-16', 'all inside vectors here'], cnt_rows)
# cross-check the counts by listing, small cells
chk = True
for L in (1, 2, 3):
    for n in (1, 2):
        p = L * n
        if p > K:
            continue
        for mm in range(1, p + 1):
            chk &= len(S[p - mm]) == r(p - mm)
OUT['P5_counts_by_listing_agree'] = bool(chk)
OUT['growth'] = {'all_inside_at_product_p_over_p^4': {p: round(sum(r(j) for j in range(0, p)) / p ** 4, 2) for p in (5, 10, 20, 40, 80, 160)},
                 'textbook_limit': round(240 * (math.pi ** 4 / 90) / 4, 2)}

# roots at right angles: a root and a light vector for comparison are endless; inside vectors finite (in the list above)
OUT['right_angles_note'] = {'(0,1,1)': right_angle_roots((ZERO, 1, 1)), '(0,1,2)': right_angle_roots((ZERO, 1, 2)),
                            '(0,1,3)': right_angle_roots((ZERO, 1, 3)), '(0,2,1)': right_angle_roots((ZERO, 2, 1)),
                            '(0,2,2)': right_angle_roots((ZERO, 2, 2)), '(a root,2,1)': right_angle_roots((al, 2, 1)),
                            '(0,3,1)': right_angle_roots((ZERO, 3, 1)), '(0,3,3)': right_angle_roots((ZERO, 3, 3))}
OUT['right_angles_by_level'] = {nm: {str(k): c for k, c in sorted(Counter({l: 0 for l in ()}).items())} or
                                {str(l): sum(c for (l_, k_), c in roots_pairing(v, 0).items() if l_ == l)
                                 for l in sorted({l_ for (l_, k_) in roots_pairing(v, 0)})}
                                for nm, v in (('(0,1,1)', (ZERO, 1, 1)), ('(0,1,2)', (ZERO, 1, 2)), ('(0,2,1)', (ZERO, 2, 1)),
                                              ('(a root,2,1)', (al, 2, 1)), ('(0,2,2)', (ZERO, 2, 2)))}

# kinds of one square that the two counts above do not part: the roots that pair to plus one
OUT['same_square_minus_12_three_vectors'] = {nm: {'pairs_of_roots': two_root_ways(v), 'roots_at_right_angles': right_angle_roots(v),
                                                 'roots_pairing_plus_one': sum(roots_pairing(v, 1).values()),
                                                 'roots_pairing_plus_two': sum(roots_pairing(v, 2).values())}
                                            for nm, v in (('(0,1,6)', (ZERO, 1, 6)), ('(0,2,3)', (ZERO, 2, 3)), ('(0,3,2)', (ZERO, 3, 2)),
                                                          ('(0,6,1)', (ZERO, 6, 1)))}
# (b) an inside vector kept by half-step F: level two, x.theta = -2, x at right angles to nodes 7, 5, 2, 3
fx = [x for x in cand + [tuple(int(c) for c in y) for y in S[4]] + [tuple(int(c) for c in y) for y in S[5]]
      if pr(x, TH) == -2 and all(pr(x, e8.node(j)) == 0 for j in (6, 4, 1, 2))]
fx.sort(key=h1)
exF = []
for x in fx[:3]:
    n = h1(x) // 2 + 1
    v = (x, 2, n)
    assert Fh(to10(v)) == to10(v) and sq(v) < 0
    exF.append({'E8_part': list(x), 'half_square': h1(x), 'level': 2, 'frame': n, 'square': sq(v), 'labels': labels(x),
                'kept_by_G_too': G9(to10(v)) == to10(v)})
OUT['inside_kept_by_F_at_level_two'] = {'E8_parts_of_half_square_up_to_5': len(fx), 'by_half_square': dict(Counter(h1(x) for x in fx)), 'examples': exF}
mth = to10((vneg(TH), 2, 1))
OUT['closing_mirror_keeps_minus_top_root_2_1'] = mir(8, mth) == mth and form10(mth) == -2
OUT['closing_mirror_moves_0_2_1'] = mir(8, to10((ZERO, 2, 1))) != to10((ZERO, 2, 1))
OUT['inside_kept_by_G'] = {'(0,1,1)_by_G_nine': G9(N011) == N011, '(0,1,1)_by_G_with_tenth': G10(N011) == N011,
                           '(0,1,1)_by_F': Fh(N011) == N011, '(0,2,3)_by_G_nine': G9(to10((ZERO, 2, 3))) == to10((ZERO, 2, 3)),
                           '(0,2,3)_by_G_with_tenth': G10(to10((ZERO, 2, 3))) == to10((ZERO, 2, 3))}
# examples into the table of kept things
for row in TABLES:
    if row['id'] == 'fixed_by_moves':
        for rr in row['rows']:
            if rr[0] in ('half-step G (nine)', 'half-step G with the tenth'):
                rr[4] = '(0, 1, 1), square -2; none of level one is kept by F'
            if rr[0] == 'half-step F':
                rr[4] = '(minus the top root, 2, 1), square -2; nothing of an odd level is kept'
            if rr[0].startswith('mirror of node'):
                rr[4] = '(0, 1, 1) and every (0, L, n)'
            if rr[0] == 'mirror of the closing node':
                rr[4] = '(minus the top root, 2, 1): every (x, L, n) with x paired with the top root = minus L'
            if rr[0] == 'the tenth mirror':
                rr[4] = '(0, 1, 1) and every (x, L, L)'
# more tables for the page
tb('inside_small', 'The smallest inside vectors, one row for each kind met',
   'Each row: where it sits, its square, the pairs of roots that add to it by the levels of the two, and the roots at right angles to it.',
   ['level', 'frame', 'half-square of the E8 part', 'E8 parts of that half-square', 'square', 'whole multiple of a smaller vector',
    'pairs of roots, by the two levels', 'pairs in all', 'roots at right angles', 'roots pairing to plus one'],
   [[e_['level'], e_['frame'], e_['half_square_of_E8_part'], e_['how_many_such_E8_parts'], e_['square'], e_['whole_multiple'],
     e_['pairs_of_roots_by_levels'], e_['pairs_of_roots_total'], e_['roots_at_right_angles'], e_['roots_pairing_plus_one']]
    for e_ in inside_list])
kk = defaultdict(set)
for e_ in inside_list:
    kk[e_['square']].add((e_['pairs_of_roots_total'], e_['roots_at_right_angles'], e_['whole_multiple']))
for nm_, d_ in OUT['same_square_minus_12_three_vectors'].items():
    pass
tb('kinds_by_square', 'Kinds of inside vector of one square, told apart by two counts that all ten mirrors keep',
   'One square can hold several kinds; the kind with a whole frame of 240 at right angles occurs at every square.',
   ['square', 'pairs of roots adding to it', 'roots at right angles', 'whole multiple'],
   [[s_, a_, b_, c_] for s_ in sorted(kk, reverse=True) for (a_, b_, c_) in sorted(kk[s_])])
tb('three_places', 'Level-three inside vectors as three places',
   'Finite, because all three levels are above nought; with a stack root among the three the ways are endless.',
   ['vector', 'square', 'ordered triples of places, by the three frames', 'ordered triples in all'],
   [[t_['vector'], t_['square'], t_['ordered_triples_of_places_by_their_frames'], t_['ordered_total']] for t_ in three])
tb('composites', 'The composites already named on the clean crystal, placed',
   'Each is a whole vector of E8 of half-square h: on the stack it is beside; at level L it is a root at frame (h - 1)/L, on the light line at h/L, inside above that.',
   ['composite', 'half-square h', 'labels', 'level 1: root at frame / light at / inside from', 'level 2', 'level 3'],
   [[c_['name'], c_['half_square'], lab_s(tuple(c_['E8_part']))] +
    ['%s / %s / %s' % (b_['a_root_at_frame'], b_['light_line_at_frame'], b_['inside_from_frame']) for b_ in c_['by_level']]
    for c_ in comp])
tb('track_day', 'One level-one inside vector, (electron of copy 1, 1, 3), followed for a day of the nine',
   'It stays three frames above its place the whole day; the charge read on its E8 part does not stay.',
   ['double half-step', 'half-square of x', 'frame', 'frames above its place', 'charge read on x', 'x along T'],
   [[t_['double_half_step'], t_['half_square_of_x'], t_['frame'], t_['frames_above_its_place'], t_['charge_read_on_x'], t_['x_along_T']] for t_ in trk])
tb('all_ten', 'Three inside vectors under all ten as a step (level, frame) every third double half-step',
   'The square is kept and both level and frame stay above nought; they grow together.',
   ['vector'] + ['double %d' % k_ for k_ in range(0, 31, 3)],
   [[t_['vector']] + ['%d, %d' % (e_['level'], e_['frame']) for e_ in t_['track']] for t_ in trk10])
NOTE = {'what': 'Atlas of the stack and the web: the inside vectors, by name. Tables as data for a page.',
        'run': 'sims/run1407', 'note': 'notes/atlas-stack-web/inside-vectors.md', 'date': '2026-11-28',
        'standing': 'computed exactly, one round, not read hostile; names assumed; nothing adopted; a drawing, not a result',
        'put_in': ['E8 and the tower\'s order of its eight nodes', 'the closing node ninth (on node 8), the tenth node on the closing node',
                   'coordinates of Physics/Billiard/Ten: E8 part x, level, frame; square = x.x - 2 level frame',
                   'a place = a root at level one', 'the names and labels of notes/ATLAS.md (tower/standard_model.py, tower/charges.py), read on the E8 part of a web vector',
                   'for the moves: the uncut half-steps F then G, the tenth joining G, the day\'s vector T = (1,0,0,3,0,2,0,1) (run 1404)'],
        'tables': TABLES,
        'labels_by_half_square': OUT['labels_by_half_square'],
        'least_half_square_for_each_size_of_charge': OUT['least_half_square_for_each_size_of_charge'],
        'kinds_under_shifts': OUT['kinds_under_shifts'],
        'same_square_minus_12': OUT['same_square_minus_12_three_vectors'],
        'node_alone_vectors': duals, 'composites': comp, 'named_sums': ex_data, 'light_line_examples': light,
        'labels_of_T': OUT['labels_of_T'], 'growth': OUT['growth'],
        'regions': {'beside': 'level times frame below the half-square of the E8 part', 'a root': 'level times frame = half-square less one',
                    'light line': 'level times frame = half-square', 'inside': 'level times frame above the half-square; square = -2 (level times frame less half-square)'}}
with open(os.path.join(os.path.dirname(os.path.dirname(HERE)), 'notes', 'atlas-stack-web', 'inside-vectors.json'), 'w') as fh:
    json.dump(json.loads(json.dumps(NOTE, default=lambda o: int(o) if isinstance(o, np.integer) else str(o))), fh, indent=1, ensure_ascii=False)
OUT['overflow'] = [str(o) for o in OVERFLOW[:20]]
OUT['overflow_count'] = len(OVERFLOW)
OUT['tables'] = TABLES
OUT['seconds'] = round(time.time() - t0, 1)


def clean(o):
    if isinstance(o, dict):
        return {str(k): clean(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)):
        return [clean(v) for v in o]
    if isinstance(o, (np.integer,)):
        return int(o)
    if isinstance(o, Fr):
        return fs(o)
    return o


with open(os.path.join(HERE, 'results.json'), 'w') as fh:
    json.dump(clean(OUT), fh, indent=1, ensure_ascii=False)
print('done', OUT['seconds'], 'overflow', len(OVERFLOW))
