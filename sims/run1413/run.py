"""Run 1413: the diagram with eleven nodes (atlas sheet). Exact whole numbers and fractions.
Put in: E8 and the tower's order of nodes (tower/e8.py); ninth node on node 8, tenth on the ninth,
ELEVENTH ON THE TENTH ONLY; the coordinates of Physics/Billiard/Ten for the web (level = number on node 10,
frame = number on node 9 less level, E8 part = first eight less (node 9) times the top root)."""
import sys, os, json, time, math
from fractions import Fraction as Fr
from collections import Counter
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', '..'))
from tower import e8

t0 = time.time()
OUT = {}
C8 = np.array(e8.CARTAN, dtype=np.int64)
TH = np.array(e8.THETA, dtype=np.int64)
ROOTS = np.array(e8.ROOTS, dtype=np.int64)

def chain(n):
    C = np.zeros((n, n), dtype=np.int64)
    C[:8, :8] = C8
    for i in range(8, n):
        C[i, i] = 2
        C[i - 1, i] = C[i, i - 1] = -1
    return C
C10, C11 = chain(10), chain(11)

def det_exact(M):
    n = len(M); A = [[Fr(int(x)) for x in row] for row in M]; d = Fr(1)
    for i in range(n):
        p = next((r for r in range(i, n) if A[r][i] != 0), None)
        if p is None: return Fr(0)
        if p != i: A[i], A[p] = A[p], A[i]; d = -d
        d *= A[i][i]
        for r in range(i + 1, n):
            f = A[r][i] / A[i][i]
            for c in range(i, n): A[r][c] -= f * A[i][c]
    return d
def inv_exact(M):
    n = len(M); A = [[Fr(int(x)) for x in row] + [Fr(int(i == j)) for j in range(n)] for i, row in enumerate(M)]
    for i in range(n):
        p = next(r for r in range(i, n) if A[r][i] != 0); A[i], A[p] = A[p], A[i]
        pv = A[i][i]; A[i] = [x / pv for x in A[i]]
        for r in range(n):
            if r != i and A[r][i] != 0:
                f = A[r][i]; A[r] = [a - f * b for a, b in zip(A[r], A[i])]
    return [row[n:] for row in A]

# ---------------------------------------------------------------- (a) determinants and signs
OUT['det_by_nodes'] = {n: str(det_exact(chain(n))) for n in (8, 9, 10, 11)}
OUT['det_nine_minus_n'] = all(det_exact(chain(n)) == 9 - n for n in (8, 9, 10, 11))
ev = np.linalg.eigvalsh(C11.astype(float))
OUT['signature_11'] = {'plus': int((ev > 1e-9).sum()), 'minus': int((ev < -1e-9).sum()), 'zero': int((abs(ev) <= 1e-9).sum())}
ev10 = np.linalg.eigvalsh(C10.astype(float))
OUT['signature_10'] = {'plus': int((ev10 > 1e-9).sum()), 'minus': int((ev10 < -1e-9).sum())}
print('det', OUT['det_by_nodes'], OUT['signature_11'])

# ---------------------------------------------------------------- web coordinates
def to10(x, L, f):
    c9 = f + L
    return [int(x[i]) + c9 * int(TH[i]) for i in range(8)] + [c9, L]
def from10(t):
    return (tuple(int(t[i] - t[8] * TH[i]) for i in range(8)), int(t[9]), int(t[8] - t[9]))
def h1(x):
    x = np.array(x, dtype=np.int64); return int(x @ C8 @ x) // 2

# (b) omega: web vector with pairing 1 on the tenth node and 0 on the others
Ci = inv_exact(C10)
om_coef = [Ci[i][9] for i in range(10)]          # omega = sum om_coef[i] * node_i
assert all(c.denominator == 1 for c in om_coef)
om = [int(c) for c in om_coef]
OUT['omega_numbers_on_ten_nodes'] = om
OUT['omega_in_coordinates'] = [list(from10(om)[0]), from10(om)[1], from10(om)[2]]
om_sq = int(np.array(om) @ C10 @ np.array(om))
OUT['omega_square'] = om_sq
v11 = om + [0]; v11[10] = 1                      # v = eleventh root + omega
v11 = np.array(om + [1])
pair_v_nodes = [int(x) for x in (C11 @ v11)]
OUT['v_numbers_on_eleven_nodes'] = [int(c) for c in v11]
OUT['v_pairings_with_the_eleven_nodes'] = pair_v_nodes
OUT['v_square'] = int(v11 @ C11 @ v11)
OUT['omega_all_nonpositive'] = bool(all(c <= 0 for c in om))
# the eleventh node's root in (y, k): y = -omega
OUT['eleventh_root_y'] = [list(from10([-c for c in om])[0]), from10([-c for c in om])[1], from10([-c for c in om])[2]]
OUT['eleventh_root_y_square'] = om_sq
print('omega', OUT['omega_in_coordinates'], 'sq', om_sq, 'v sq', OUT['v_square'], 'pairings', pair_v_nodes)

# the decomposition: eleven-vector c <-> (y, k): k = c[10], y = web part - k*omega
OM = np.array(om, dtype=np.int64)
def eleven_from(x, L, f, k):
    t = np.array(to10(x, L, f), dtype=np.int64) + k * OM
    return np.concatenate([t, [k]])
def split_eleven(c):
    k = int(c[10]); t = np.array(c[:10], dtype=np.int64) - k * OM
    return from10(t), k
def web_form(a, b):
    (x, L, f), (y, M, g) = a, b
    return int(np.array(x) @ C8 @ np.array(y)) - (L * g + M * f)
rng = np.random.default_rng(3); ok = True
for _ in range(3000):
    c1 = rng.integers(-5, 6, 11); c2 = rng.integers(-5, 6, 11)
    a, ka = split_eleven(c1); b, kb = split_eleven(c2)
    ok &= int(c1 @ C11 @ c2) == web_form(a, b) + 2 * ka * kb
    ok &= (eleven_from(*a[0:1], a[1], a[2], ka) == c1).all() if False else True
OUT['form_is_web_plus_2kk'] = bool(ok)
# round trip
ok2 = True
for _ in range(500):
    c1 = rng.integers(-6, 7, 11); (x, L, f), k = split_eleven(c1)
    ok2 &= bool((eleven_from(x, L, f, k) == c1).all())
OUT['round_trip'] = bool(ok2)
# the eleventh mirror in (y,k): k' = L - k, f' = f + L - 2k
ok3 = True
for _ in range(2000):
    c = rng.integers(-6, 7, 11); (x, L, f), k = split_eleven(c)
    p = int(C11[10] @ c); w = c.copy(); w[10] -= p
    (x2, L2, f2), k2 = split_eleven(w)
    ok3 &= (x2 == x and L2 == L and k2 == L - k and f2 == f + L - 2 * k)
OUT['eleventh_mirror_formula'] = bool(ok3)
# fundamental weight of the eleventh node = last column of the inverse
Ci11 = inv_exact(C11)
OUT['eleventh_weight_numbers'] = [str(Ci11[i][10]) for i in range(11)]
OUT['eleventh_weight_square'] = str(Ci11[10][10])
OUT['eleventh_weight_is_v_over_2'] = all(Ci11[i][10] == Fr(int(v11[i]), 2) for i in range(11))
print('forms', OUT['form_is_web_plus_2kk'], OUT['round_trip'], OUT['eleventh_mirror_formula'], OUT['eleventh_weight_is_v_over_2'])

# ---------------------------------------------------------------- E8 vectors up to half-square K
def hh(X):
    X = np.atleast_2d(X); return np.einsum('ij,jk,ik->i', X, C8, X) // 2
def sigma3(k): return sum(d ** 3 for d in range(1, k + 1) if k % d == 0)
def r(k):
    if k < 0: return 0
    return 1 if k == 0 else 240 * sigma3(k)
K = 10
OFF, B = 40, 80
def keys(X):
    k = np.zeros(len(X), dtype=np.int64)
    for j in range(8): k = k * B + (X[:, j] + OFF)
    return k
allv = np.zeros((1, 8), dtype=np.int64); allk = keys(allv); front = allv
while len(front):
    new = []
    for i in range(0, len(front), 3000):
        c = (front[i:i + 3000, None, :] + ROOTS[None, :, :]).reshape(-1, 8)
        c = c[hh(c) <= K]; kk = keys(c); _, idx = np.unique(kk, return_index=True); new.append(c[idx])
    c = np.concatenate(new); kk = keys(c); kk, idx = np.unique(kk, return_index=True); c = c[idx]
    m = ~np.isin(kk, allk); front = c[m]
    allv = np.concatenate([allv, front]); allk = np.concatenate([allk, kk[m]])
H = hh(allv); S = {k: allv[H == k] for k in range(K + 1)}
OUT['e8_counts_ok'] = all(len(S[k]) == r(k) for k in range(K + 1))
print('E8 listed to half-square', K, OUT['e8_counts_ok'], round(time.time() - t0, 1))

# ---------------------------------------------------------------- (d) the reduction test (exact, no box)
def reduce_batch(W):
    """W: (n,11) integer numbers on the nodes of vectors of square 2. Returns bool array: real root?
    Real root iff all numbers have one sign and mirroring where it pairs above nought ends at a node root
    without a mixed sign on the way."""
    W = W.copy(); n = len(W)
    res = np.zeros(n, dtype=bool); active = np.ones(n, dtype=bool)
    mixed0 = (W.max(1) > 0) & (W.min(1) < 0)
    active &= ~mixed0
    sgn = np.where(W.max(1) > 0, 1, -1)
    W = W * sgn[:, None]
    for it in range(100000):
        idx = np.nonzero(active)[0]
        if len(idx) == 0: break
        sub = W[idx]
        simple = (sub.sum(1) == 1) & (sub.max(1) == 1)
        res[idx[simple]] = True; active[idx[simple]] = False
        idx = idx[~simple]; sub = sub[~simple]
        if len(idx) == 0: continue
        P = sub @ C11
        pos = P > 0
        has = pos.any(1)
        # square two and not simple and one sign: some pairing must be positive; guard anyway
        active[idx[~has]] = False
        idx = idx[has]; sub = sub[has]; P = P[has]; pos = pos[has]
        i = pos.argmax(1)
        p = P[np.arange(len(idx)), i]
        sub[np.arange(len(idx)), i] -= p
        bad = sub.min(1) < 0
        active[idx[bad]] = False
        W[idx] = sub
    return res

# self test: the node roots and a known non-root
E = np.eye(11, dtype=np.int64)
assert reduce_batch(E).all()
assert not reduce_batch(v11[None, :].astype(np.int64))[0]
print('reduction self-test ok')


# ---------------------------------------------------------------- the top of the list: half-square 9 and 10 (where level-three class-nought vectors first show)
hi = []
for k in (1, 2, 3, 4):
    for L in range(1, 14):
        for f in range(1, 30):
            h = 1 + L * f - k * k
            if h not in (9, 10): continue
            X = S[h]; n = len(X); c9 = f + L
            Wm = np.zeros((n, 11), dtype=np.int64)
            Wm[:, :8] = X + c9 * TH; Wm[:, 8] = c9; Wm[:, 9] = L
            Y = Wm[:, :10].copy()
            Wm[:, :10] += k * OM; Wm[:, 10] = k
            reach = reduce_batch(Wm)
            g = np.gcd.reduce(np.abs(Y), axis=1)
            pred = (g == 1) & (L >= k) & (f >= k)
            hi.append({'k': k, 'level': L, 'frame': f, 'h': h, 'square_two': n, 'real_roots': int(reach.sum()),
                       'rule_predicts': int(pred.sum()), 'disagree': int((pred != reach).sum())})
OUT['top_cells_h9_h10'] = hi
for c in hi:
    if c['disagree']: print('HIGH disagree', c)
print('high cells', len(hi), 'total disagreements', sum(c['disagree'] for c in hi), flush=True)
if os.environ.get('HIGH_ONLY'):
    sys.exit()

# ---------------------------------------------------------------- box counts
LB, FB, KB = 3, 3, 3
def gcd_row(c):
    g = 0
    for z in c: g = math.gcd(g, abs(int(z)))
    return g
cells = []
tot_dir = Counter(); tot_reach = Counter()
unreached_examples = {}
byk = {}
light_k1 = Counter()          # k=+-1 light-line vectors: (x==0?, gcd class) -> [all, reached]
for k in range(-KB, KB + 1):
    for L in range(-LB, LB + 1):
        for f in range(-FB, FB + 1):
            h = 1 + L * f - k * k
            if h < 0: continue
            X = S[h]
            n = len(X)
            c9 = f + L
            Wm = np.zeros((n, 11), dtype=np.int64)
            Wm[:, :8] = X + c9 * TH
            Wm[:, 8] = c9; Wm[:, 9] = L
            Wm[:, :10] += k * OM; Wm[:, 10] = k
            # verify squares are 2 (spot)
            if n:
                sq = np.einsum('ij,jk,ik->i', Wm[:200], C11, Wm[:200])
                assert (sq == 2).all(), (L, f, k)
            reach = np.zeros(n, dtype=bool)
            for i in range(0, n, 150000):
                reach[i:i + 150000] = reduce_batch(Wm[i:i + 150000])
            cells.append({'k': k, 'level': L, 'frame': f, 'half_square_of_E8_part': h, 'square_two': n, 'real_roots': int(reach.sum())})
            tot_dir[k] += n; tot_reach[k] += int(reach.sum())
            if (~reach).any() and (k not in unreached_examples or len(unreached_examples[k]) < 6):
                j = int(np.nonzero(~reach)[0][0])
                unreached_examples.setdefault(k, []).append({'E8_part': [int(a) for a in X[j]], 'level': L, 'frame': f, 'numbers_on_nodes': [int(a) for a in Wm[j]]})
            if abs(k) == 1:
                for j in range(n):
                    pass
    print('k', k, tot_dir[k], tot_reach[k], round(time.time() - t0, 1), flush=True)
OUT['box'] = {'level_max': LB, 'frame_max': FB, 'k_max': KB}
OUT['by_k'] = {str(k): {'square_two_in_box': tot_dir[k], 'real_roots_in_box': tot_reach[k]} for k in range(-KB, KB + 1)}
OUT['cells'] = cells
OUT['unreached_examples'] = {str(k): v for k, v in unreached_examples.items()}
print('by k', OUT['by_k'])


# ---------------------------------------------------------------- extension: bigger (level, frame), small half-square only
ext = []
for k in (1, 2, 3, 4):
    for L in range(1, 13):
        for f in range(1, 25):
            h = 1 + L * f - k * k
            if h < 0 or h > 8: continue
            if abs(L) <= LB and abs(f) <= FB: continue
            X = S[h]; n = len(X); c9 = f + L
            Wm = np.zeros((n, 11), dtype=np.int64)
            Wm[:, :8] = X + c9 * TH; Wm[:, 8] = c9; Wm[:, 9] = L
            Wm[:, :10] += k * OM; Wm[:, 10] = k
            reach = reduce_batch(Wm)
            ext.append({'k': k, 'level': L, 'frame': f, 'h': h, 'square_two': n, 'real_roots': int(reach.sum()), 'E8_part_zero': bool(h == 0)})
OUT['extension_cells'] = ext
rule = True
for c in cells + ext:
    if c['real_roots'] and c['k'] != 0:
        s_ = 1 if c['k'] > 0 else -1
        if not (s_ * c['level'] >= 0 and s_ * c['frame'] >= 0): rule = False
OUT['reached_have_level_and_frame_of_the_sign_of_k'] = rule
print('extension', len(ext), rule)


# ---------------------------------------------------------------- the rule, tested vector by vector
def rule_test(kmax=4):
    tot = 0; wrong = 0; by = Counter()
    for k in range(1, kmax + 1):
        for L in range(-LB, 13):
            for f in range(-FB, 25):
                h = 1 + L * f - k * k
                if h < 0 or h > 8: continue
                X = S[h]; n = len(X); c9 = f + L
                Wm = np.zeros((n, 11), dtype=np.int64)
                Wm[:, :8] = X + c9 * TH; Wm[:, 8] = c9; Wm[:, 9] = L
                Y = Wm[:, :10].copy()
                Wm[:, :10] += k * OM; Wm[:, 10] = k
                reach = reduce_batch(Wm)
                g = np.gcd.reduce(np.abs(Y), axis=1)
                prim = (g == 1)
                pure = (X == 0).all(1) & (h == 0) & ((L == 0) | (f == 0)) & (g == 1)
                pred = (prim & (L >= k) & (f >= k)) | ((k == 1) & pure & (L >= 0) & (f >= 0))
                bad = int((pred != reach).sum()); tot += n; wrong += bad
                by[k] += n
    return tot, wrong
tt, ww = rule_test()
OUT['rule_test'] = {'vectors_tested': tt, 'disagreements': ww, 'half_square_tested': 'up to 8',
 'rule': 'for k>=1 and half-square of the E8 part up to 8: real root iff y is not a multiple (gcd of its ten numbers 1) and level>=k and frame>=k, or (k=1) y is a pure step. It FAILS at half-square 9 (k=2, level 3 frame 4 and level 4 frame 3: 240 each are not reached): the level-one kind (the orbit of (0,1,3)) is never reached; see top_cells_h9_h10. k<0 by the opposite'}
print('rule test', tt, ww)

# ---------------------------------------------------------------- walk (consistency): mirrors from the node roots, box-bounded
def walk(lbox, fbox, kbox, prodmax):
    start = [tuple(int(i == j) for j in range(11)) for i in range(11)]
    seen = set(start); st = list(start)
    Cl = [[int(a) for a in row] for row in C11]
    nb = [[j for j in range(11) if Cl[i][j] and j != i] for i in range(11)]
    while st:
        v = st.pop()
        for i in range(11):
            p = 2 * v[i] - sum(v[j] for j in nb[i])
            if p == 0: continue
            w = list(v); w[i] -= p
            (x, L, f), k = split_eleven(np.array(w))
            if abs(L) > lbox or abs(f) > fbox or abs(k) > kbox or L * f > prodmax: continue
            w = tuple(w)
            if w not in seen: seen.add(w); st.append(w)
    return seen
wl = walk(3, 3, 3, 9)
wcnt = Counter()
for w in wl:
    (x, L, f), k = split_eleven(np.array(w))
    if abs(L) <= LB and abs(f) <= FB: wcnt[(k, L, f)] += 1
cmp_ok = True; walk_less = 0
for c in cells:
    a = wcnt.get((c['k'], c['level'], c['frame']), 0)
    if a > c['real_roots']: cmp_ok = False
    if a < c['real_roots']: walk_less += 1
OUT['walk_consistent_with_reduction'] = {'walk_never_exceeds': cmp_ok, 'cells_where_walk_found_fewer': walk_less, 'walked_vectors': len(wl)}
print('walk', OUT['walk_consistent_with_reduction'], round(time.time() - t0, 1))

# ---------------------------------------------------------------- light-line vectors at k = +-1, by kind
def classify_light(k):
    rows = Counter()
    for L in range(-LB, LB + 1):
        for f in range(-FB, FB + 1):
            h = L * f      # k^2 = 1 : h = 1 + L f - 1
            if h < 0: continue
            X = S[h]; n = len(X); c9 = f + L
            Wm = np.zeros((n, 11), dtype=np.int64)
            Wm[:, :8] = X + c9 * TH; Wm[:, 8] = c9; Wm[:, 9] = L
            Wm[:, :10] += k * OM; Wm[:, 10] = k
            reach = reduce_batch(Wm)
            # y itself: ten numbers
            Y = np.zeros((n, 10), dtype=np.int64); Y[:, :8] = X + c9 * TH; Y[:, 8] = c9; Y[:, 9] = L
            for j in range(n):
                g = gcd_row(Y[j]); lab = 'x=0' if h == 0 and not X[j].any() else 'x!=0'
                prim = 'y=0' if g == 0 else ('primitive' if g == 1 else 'multiple')
                key = (lab, prim, 'level=0' if L == 0 else 'level!=0')
                rows[key + (bool(reach[j]),)] += 1
    return rows
for k in (1, -1):
    rr = classify_light(k)
    OUT['light_line_k%+d' % k] = {' | '.join(map(str, key[:3])) + (' reached' if key[3] else ' NOT reached'): v for key, v in sorted(rr.items(), key=str)}
    print('light', k, dict(rr))
OUT['v_itself_reached'] = bool(reduce_batch(v11[None, :].astype(np.int64))[0])
# the reflection in v: does it keep the eleven node roots a root system? image of the eleventh root
im = eleven_from(*from10([-c for c in om]), -1)
OUT['image_of_eleventh_root_under_k_to_minus_k'] = {'numbers_on_nodes': [int(a) for a in im], 'is_real_root': bool(reduce_batch(im[None, :])[0])}

# ---------------------------------------------------------------- k = +-2: the two kinds by level
kinds2 = {}
for c in cells:
    if abs(c['k']) == 2:
        kinds2.setdefault((c['level'], c['frame']), []).append((c['k'], c['square_two'], c['real_roots']))
OUT['k2_by_level_frame'] = {f'{a},{b}': v for (a, b), v in sorted(kinds2.items())}

# ---------------------------------------------------------------- (4) formula counts vs direct
OUT['direct_matches_formula'] = all(c['square_two'] == r(c['half_square_of_E8_part']) for c in cells)

# ---------------------------------------------------------------- the named web things and the eleventh mirror
def img(x, L, f, k):
    ip = L                        # <y, omega> = level
    return (x, L, f + L - 2 * k, L - k)  # E8 part, level, frame, k
named = [
    ('pure frame step (0,0,1)', (0, 0, 1), 0), ('pure level step (0,1,0)', (0, 1, 0), 0),
    ('smallest body (0,1,1)', (0, 1, 1), 0), ('tenth node root (0,1,-1)', (0, 1, -1), 0),
    ('a place, E8 part a root (a,1,0)', ('a', 1, 0), 0),
    ('place plus its opposite root place, (0,2,0)', (0, 2, 0), 0),
    ('light-line vector (a,1,1) at k=0', ('a', 1, 1), 0),
    ('eleventh node root (0,0,1) with k=1', (0, 0, 1), 1), ('v itself (0,0,0) with k=1', (0, 0, 0), 1),
    ('stack root (a,0,0) at k=0', ('a', 0, 0), 0), ('stack root (a,0,0) at k=1', ('a', 0, 0), 1),
]
rows = []
for nm, (x, L, f), k in named:
    f2 = f + L - 2 * k; k2 = L - k
    rows.append({'thing': nm, 'level': L, 'frame': f, 'k': k, 'after_eleventh_mirror': {'frame': f2, 'k': k2},
                 'parity_of_k_before': k % 2, 'after': k2 % 2})
OUT['eleventh_mirror_on_named'] = rows

# ---------------------------------------------------------------- the dual (half) vectors
half = Counter()
for kk2 in range(1, 8, 2):              # k = kk2/2
    kq = Fr(kk2, 2)
    for L in range(-LB, LB + 1):
        for f in range(-FB, FB + 1):
            pass
# squares of half-vectors: y^2 + 2 k^2 with k = n + 1/2; the least: v/2 square 1/2
OUT['half_vectors_squares_one_half'] = {'k=+-1/2': 'y square 0 (light line)', 'k=+-3/2': 'y square -4 (m = 2)', 'k=+-5/2': 'y square -12 (m = 6)',
                                         'rule': 'y square = 1/2 - 2 k^2 ; m = (2k)^2/4 ... m = k^2 - 1/4'}
# count of half-vectors of square 1/2 by k in the box
hv = {}
for kk2 in (1, 3, 5):
    k = Fr(kk2, 2); ysq = Fr(1, 2) - 2 * k * k      # = -2m, m = k^2 - 1/4
    m = -ysq / 2; assert m.denominator == 1
    m = int(m); cnt = 0
    for L in range(-LB, LB + 1):
        for f in range(-FB, FB + 1):
            h = L * f - m
            if h >= 0: cnt += r(h)
    hv[kk2] = {'m': m, 'count_per_sign_of_k_in_box': cnt}
OUT['half_vectors_of_square_one_half'] = {('k=%d/2' % a): v for a, v in hv.items()}

# ---------------------------------------------------------------- (5) leaving out one node
def comp(M, nodes):
    nodes = list(nodes); seen = set(); comps = []
    for s in nodes:
        if s in seen: continue
        st = [s]; cc = []
        seen.add(s)
        while st:
            a = st.pop(); cc.append(a)
            for b in nodes:
                if b not in seen and M[a, b] != 0 and a != b: seen.add(b); st.append(b)
        comps.append(sorted(cc))
    return comps
def count_roots(M, nodes, cap=400):
    n = len(nodes); sub = M[np.ix_(nodes, nodes)]
    st = [tuple(int(i == j) for j in range(n)) for i in range(n)]; seen = set(st); q = list(st)
    while q:
        v = q.pop()
        for i in range(n):
            p = int(sum(sub[i, j] * v[j] for j in range(n)))
            if p:
                w = list(v); w[i] -= p; w = tuple(w)
                if w not in seen:
                    seen.add(w); q.append(w)
                    if len(seen) > cap: return None
    return len(seen)
omit = []
for o in range(11):
    nodes = [i for i in range(11) if i != o]
    pieces = []
    for cc in comp(C11, nodes):
        sub = C11[np.ix_(cc, cc)]
        e = np.linalg.eigvalsh(sub.astype(float))
        kind = 'finite' if e.min() > 1e-9 else ('affine (one direction of nought)' if abs(e.min()) < 1e-9 and e.max() > 0 else 'indefinite')
        if e.min() < -1e-9: kind = 'indefinite'
        nr = count_roots(C11, cc) if kind == 'finite' else None
        pieces.append({'nodes': [i + 1 for i in cc], 'det': str(det_exact(sub)), 'kind': kind, 'roots': nr})
    omit.append({'left_out_node': o + 1, 'pieces': pieces})
OUT['leave_one_out'] = omit
for o in omit: print('omit', o)
OUT['seconds'] = round(time.time() - t0, 1)
json.dump(OUT, open(os.path.join(os.path.dirname(__file__), 'results.json'), 'w'), indent=1, default=str)
print('done', OUT['seconds'])
