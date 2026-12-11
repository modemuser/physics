"""Run 1406: levels two and three of the web, by shape. Exact integer counts (fractions for two checks).
Put in: E8 and the tower's order of nodes (tower/e8.py); the ninth node closes on node 8, the tenth hangs on
the ninth; coordinates of Physics/Billiard/Ten as in run 1403: a web vector is (E8 part x, level, frame) with square
(x,x) - 2 level frame.  A root: half-square of x = 1 + level*frame.  Tilt = x / level.
Names: tower/standard_model.py, sorted into the eleven kinds of run 1402."""
import sys, json, os, time
from fractions import Fraction as Fr
from collections import Counter, defaultdict
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', '..'))
from tower import e8, standard_model as sm

t0 = time.time()
C8 = np.array(e8.CARTAN, dtype=np.int64)
ROOTS = np.array(e8.ROOTS, dtype=np.int64)
RIDX = {tuple(v): i for i, v in enumerate(e8.ROOTS)}
R = {}

def hh(X):
    X = np.atleast_2d(X)
    return np.einsum('ij,jk,ik->i', X, C8, X) // 2

def pr(X, Y):
    return np.atleast_2d(X) @ C8 @ np.atleast_2d(Y).T

def sigma3(k):
    return sum(d ** 3 for d in range(1, k + 1) if k % d == 0)

def r(k):
    return 0 if k < 0 else (1 if k == 0 else 240 * sigma3(k))

K = 7
OFF, B = 40, 80
def keys(X):
    k = np.zeros(len(X), dtype=np.int64)
    for j in range(8):
        k = k * B + (X[:, j] + OFF)
    return k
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
assert all(len(S[k]) == r(k) for k in range(K + 1))
print('E8 vectors to half-square', K, len(allv), round(time.time() - t0, 1))

def cls(X, L):
    X = np.atleast_2d(X)
    k = np.zeros(len(X), dtype=np.int64)
    for j in range(8):
        k = k * L + (X[:, j] % L)
    return k

# ---------------------------------------------------------------- names
d = sm.build()
THREE = [(1, 0, 0), (1, 1, 0), (1, 1, 1)]; FOURTH = (-3, -2, -1)
def kind(i):
    row = d["rows"][i]; g = row["g"]
    if g == "carriers":
        return "colour's six" if row["name"].startswith("colour") else "the weak pair"
    if g == "leptoquark": return "slab 4"
    if g == "slab5": return "slab 5"
    if g == "weakpair": return "Higgs-shaped"
    if g == "coltrip": return "triplets of the tens"
    if g == "nocharge": return "carriers between copies"
    c = d["COPY"][e8.ROOTS[i]]
    if c in THREE: return "the three copies"
    if c == FOURTH: return "the fourth copy"
    if tuple(-x for x in c) in THREE: return "mirrors of the three copies"
    return "mirror of the fourth copy"
KIND = [kind(i) for i in range(240)]
NAME = [d["rows"][i]["name"] for i in range(240)]
KINDS = ["colour's six", "the weak pair", "slab 4", "slab 5", "the three copies", "the fourth copy",
         "mirrors of the three copies", "mirror of the fourth copy", "Higgs-shaped", "triplets of the tens",
         "carriers between copies"]
MATTER = {"the three copies", "the fourth copy", "mirrors of the three copies", "mirror of the fourth copy"}
G = ROOTS @ C8 @ ROOTS.T

# ================================================================ LEVEL TWO
L2 = {}
# classes of E8 modulo 2, by kind, with the counts of their members by half-square
ck = cls(allv, 2)
zero2 = int(cls(np.zeros((1, 8), dtype=np.int64), 2)[0])
rootcls = set(int(c) for c in cls(S[1], 2))
allcls = np.unique(ck)
R['classes_mod2_seen'] = int(len(allcls))
def ctype2(c):
    return 'nought' if c == zero2 else ('a root with its opposite' if c in rootcls else 'even, not nought')
prof = defaultdict(set)
for c in allcls:
    m = ck == c
    prof[ctype2(int(c))].add(tuple(int((H[m] == k).sum()) for k in range(K + 1)))
L2['classes_mod2'] = {t: {'classes': sum(1 for c in allcls if ctype2(int(c)) == t),
                          'members_by_half_square_0_to_7': [list(p) for p in sorted(prof[t])]} for t in prof}
print('mod 2 classes', L2['classes_mod2'])

# one net: that of node 1's root, members to frame 3
A = ROOTS[RIDX[e8.node(0)]]
cA = int(cls(A, 2)[0])
net = allv[ck == cA]; nh = hh(net); nf = (nh - 1) // 2
L2['one_net_counts_by_frame'] = {int(f): int((nf == f).sum()) for f in range(4)}
P = pr(net, net) - 2 * (nf[:, None] + nf[None, :])
L2['pairings_inside_one_net'] = {int(k): int(v) for k, v in sorted(Counter(P.ravel().tolist()).items(), reverse=True)}
# from the lowest root of the net: pairings with the rest of its net, by frame of the other
lo = int(np.where((net == A).all(1))[0][0])
byf = defaultdict(Counter)
for j in range(len(net)):
    byf[int(nf[j])][int(P[lo, j])] += 1
L2['from_lowest_root_inside_its_net'] = {f: dict(sorted(c.items(), reverse=True)) for f, c in sorted(byf.items())}
# net neighbours (pairing -2) differ by twice a root?
nb = np.where(P[lo] == -2)[0]
dif = net[nb] - A
L2['net_neighbours_of_lowest_within_frames_0_3'] = int(len(nb))
L2['net_neighbours_differ_by_twice_a_root'] = bool(all(tuple((v // 2).tolist()) in RIDX and (v % 2 == 0).all() for v in dif))
# the lowest two
L2['lowest_two_pair_to'] = int(pr(A, -A)[0, 0] - 0)
# frame-one ring: each half-square-3 vector is a sum of two roots in how many ordered ways, and their pairing
x3 = S[3][:400]
ways = Counter(); prs = Counter()
for x in x3:
    y = x[None, :] - ROOTS
    ok = hh(y) == 1
    ways[int(ok.sum())] += 1
    for i in np.where(ok)[0]:
        prs[int(pr(ROOTS[i], y[i])[0, 0])] += 1
L2['half_square_3_as_two_roots_ordered_ways'] = dict(ways); L2['their_pairing'] = dict(prs)
# frame-one ring of net A is A + 2u, u meeting A?
ring1 = net[nf == 1]
us = [(v - A) // 2 for v in ring1]
L2['frame_one_ring_is_root_plus_twice_a_neighbour'] = bool(all(tuple(u.tolist()) in RIDX and G[RIDX[tuple(A.tolist())], RIDX[tuple(u.tolist())]] == -1 for u in us))

# how the nets sit to each other.  The 120 chi:
chi_of = {}
for i, v in enumerate(e8.ROOTS):
    chi_of.setdefault(int(cls(np.array(v), 2)[0]), []).append(i)
assert len(chi_of) == 120 and all(len(v) == 2 for v in chi_of.values())
chis = sorted(chi_of)
rep = {c: chi_of[c][0] for c in chis}
rel = Counter(abs(int(G[rep[cA], rep[c]])) for c in chis)
L2['one_chi_against_the_120'] = {'itself (pairing 2)': rel[2], 'pairing plus or minus one': rel[1], 'at right angles': rel[0]}
# between nets: pairings of the roots of net A (frames 0..1) with those of a net at pairing 1 and at pairing 0
def members(c, fmax=1):
    m = allv[ck == c]; f = (hh(m) - 1) // 2
    return m[f <= fmax], f[f <= fmax]
netA, fA = members(cA)
ex = {}
for want in (1, 0):
    c = next(c for c in chis if abs(int(G[rep[cA], rep[c]])) == want and c != cA)
    mB, fB = members(c)
    Pm = pr(netA, mB) - 2 * (fA[:, None] + fB[None, :])
    ex[want] = {int(k): int(v) for k, v in sorted(Counter(Pm.ravel().tolist()).items(), reverse=True)}
L2['pairings_between_two_nets_frames_0_1 (58 x 58)'] = {'their chi pair to plus or minus one': ex[1], 'their chi at right angles': ex[0]}
# stack roots joining a level-two root to another level-two root: roots g with (x,g) odd; by net reached
joined = {}
for name, x in (('lowest (frame 0)', A), ('a frame-1 root', ring1[0]), ('a frame-2 root', net[nf == 2][0])):
    odd = (pr(x, ROOTS)[0] % 2) == 1
    tgt = Counter(int(cls(x - ROOTS[i], 2)[0]) for i in np.where(odd)[0])
    joined[name] = {'stack roots leading to a level-two root': int(odd.sum()), 'nets reached': len(tgt),
                    'roots reached in each': sorted(set(tgt.values())), 'own net reached': cA in tgt}
L2['joined_by_stack_roots'] = joined
# triangles of nets
tri = 0
for a in chis:
    for b in chis:
        if a < b and abs(int(G[rep[a], rep[b]])) == 1:
            s = ROOTS[rep[a]] + ROOTS[rep[b]] * (-int(G[rep[a], rep[b]]))
            c = int(cls(s, 2)[0])
            if c > b: tri += 1
L2['triangles_of_three_nets'] = tri
# the nets joined to a net, by kind (for named chi)
def net_card(i):
    nbr = [j for j in range(240) if G[i, j] == -1]
    return {'chi': NAME[i], 'kind': KIND[i], 'lowest two': [NAME[i], NAME[RIDX[tuple((-ROOTS[i]).tolist())]]],
            'the 56 at frame one, by kind of the root added twice': dict(Counter(KIND[j] for j in nbr)),
            'joined nets (56), by kind of their chi': dict(Counter(tuple(sorted({KIND[j], KIND[RIDX[tuple((-ROOTS[j]).tolist())]]})) .__str__() for j in nbr)),
            'nets at right angles (63), by kind': dict(Counter(str(tuple(sorted({KIND[j], KIND[RIDX[tuple((-ROOTS[j]).tolist())]]}))) for j in range(240) if G[i, j] == 0 and tuple(ROOTS[j].tolist()) > tuple((-ROOTS[j]).tolist())))}
picks = []
seenk = set()
for i in range(240):
    if KIND[i] not in seenk:
        seenk.add(KIND[i]); picks.append(i)
picks.append(RIDX[tuple(e8.THETA)])
L2['nets_by_name'] = [net_card(i) for i in picks]
# the 120 nets by kind of chi
L2['the_120_nets_by_kind_of_chi'] = dict(Counter(str(tuple(sorted({KIND[a] for a in chi_of[c]}))) for c in chis))

# characters modulo 2: each class splits the 240 roots by parity of the pairing
char2 = defaultdict(list)
matter = np.array([KIND[i] in MATTER for i in range(240)])
cut2 = []
reps2 = {}
for c in allcls:
    m = allv[ck == c]; v = m[np.argmin(hh(m))]
    reps2[int(c)] = v
    odd = (pr(v, ROOTS)[0] % 2) == 1
    char2[ctype2(int(c))].append(int(odd.sum()))
    oddk = Counter(KIND[i] for i in np.where(odd)[0]); allk_ = Counter(KIND)
    if int(odd.sum()) and all(oddk[k] in (0, allk_[k]) for k in KINDS):
        cut2.append({'class kind': ctype2(int(c)), 'least member half-square': int(hh(v)[0]),
                     'odd half is exactly these kinds': sorted(k for k in KINDS if oddk[k]), 'odd': int(odd.sum())})
    if (odd == matter).all():
        R['matter_is_the_odd_half_of_a_class_mod_2'] = {'class kind': ctype2(int(c)), 'a least member': v.tolist(), 'least half-square': int(hh(v)[0])}
L2['roots_split_by_class_mod2 (odd count)'] = {t: dict(Counter(v)) for t, v in char2.items()}
L2['classes_mod2_that_cut_whole_kinds'] = cut2
R.setdefault('matter_is_the_odd_half_of_a_class_mod_2', None)

# two places taken together: ordered ways a level-two vector (z,2,n) is a sum of two places = members of z's
# class of half-square q+3, q = 2n - hs(z) + 1.  Direct check on examples, by frames of the two places.
def two_places(z, n):
    out = Counter()
    tot = n + 2
    for hx in range(0, tot + 1):
        hy = tot - hx
        if hx > K or hy > K: continue
        y = z[None, :] - S[hx]
        c = int((hh(y) == hy).sum())
        if c: out[(hx - 1, hy - 1)] += c
    return out
tp = []
z1 = A; z3 = S[3][0]; z5 = S[5][0]; z7 = S[7][0]; e2 = S[2][0]; e4 = next(v for v in S[4] if (v % 2).any()); tw = 2 * A
exs = [('root, frame 0', z1, 0), ('root, frame 1', z3, 1), ('root, frame 2', z5, 2), ('root, frame 3', z7, 3),
       ('beside, square 6: (root, 2, -1)', z1, -1), ('beside, square 4: (half-square 2, 2, 0)', e2, 0),
       ('beside, square 8: twice a place (0,2,-2)', np.zeros(8, dtype=np.int64), -2),
       ('light: (0,2,0), twice the level step', np.zeros(8, dtype=np.int64), 0),
       ('light: (half-square 2, 2, 1)', e2, 1), ('light: (half-square 4 not doubled, 2, 2)', e4, 2),
       ('light: (twice a root, 2, 2), twice a light vector of level one', tw, 2),
       ('inside, square -2: (root, 2, 1)', z1, 1), ('inside, square -4: (half-square 2, 2, 2)', e2, 2),
       ('inside, square -8: (0,2,2)', np.zeros(8, dtype=np.int64), 2)]
for name, z, n in exs:
    q = 2 * n - int(hh(z)[0]) + 1
    c = two_places(z, n)
    m = allv[ck == int(cls(z, 2)[0])]
    pred = int((hh(m) == q + 3).sum()) if 0 <= q + 3 <= K else None
    unordered = defaultdict(int)
    for (a, b), v in c.items():
        unordered[tuple(sorted((a, b)))] += v
    tp.append({'vector': name, 'square': 2 - 2 * q, 'q': q, 'squared distance of the two places': 2 * q + 6,
               'ordered ways': int(sum(c.values())), 'pairs': (int(sum(c.values())) + (1 if q == -3 else 0)) // 2,
               'class members of half-square q+3': pred,
               'pairs by frames of the two places': {str(k): (v // 2 if k[0] != k[1] else (v + (1 if q == -3 else 0)) // 2) for k, v in sorted(unordered.items())}})
L2['two_places_taken_together'] = tp
for t in tp: print(t)

# ================================================================ formula checks (P5, two-body split)
rng = np.random.default_rng(7)
def rand_root(L):
    while True:
        k = int(rng.integers(0, K + 1))
        x = S[k][int(rng.integers(0, len(S[k])))]
        if L == 0:
            if k == 1: return x, 0, int(rng.integers(-3, 4))
        elif (k - 1) % L == 0:
            return x, L, (k - 1) // L
ok5 = True; ok2b = True
for _ in range(3000):
    L, M = int(rng.integers(1, 6)), int(rng.integers(1, 6))
    x, _, n = rand_root(L); y, _, m = rand_root(M)
    p = int(pr(x, y)[0, 0]) - (L * m + M * n)
    dt = [Fr(int(a), L) - Fr(int(b), M) for a, b in zip(x, y)]
    hs = sum(dt[i] * int(C8[i, j]) * dt[j] for i in range(8) for j in range(8)) / 2
    ok5 &= (p == Fr(L, M) + Fr(M, L) - L * M * hs)
    tot = L + M
    internal = Fr(n + m) - Fr(int(hh(x + y)[0]), tot)
    ok2b &= (internal == Fr(L * M, tot) * hs - Fr(1, L) - Fr(1, M))
R['pairing_formula_holds'] = bool(ok5); R['two_body_split_holds'] = bool(ok2b)

# ================================================================ BOWLS, levels 1..6, and the count of nets
bowls = []
nets = {}
for L in range(1, 8):
    grid = np.array(np.meshgrid(*[np.arange(L, dtype=np.int16)] * 8, indexing='ij')).reshape(8, -1).T.astype(np.int64)
    hv = hh(grid) % L
    nets[L] = {int(k): int((hv == k).sum()) for k in range(L)}
    del grid, hv
def primes(n):
    return [p for p in range(2, n + 1) if n % p == 0 and all(p % q for q in range(2, p))]
def formula(L):
    f = Fr(L ** 7)
    for p in primes(L): f *= 1 - Fr(1, p ** 4)
    return int(f)
R['nets_by_level'] = {L: {'classes': L ** 8, 'nets of roots (half-square 1 mod L)': nets[L][1 % L], 'formula L^7 prod(1 - 1/p^4)': formula(L),
                          'classes by half-square mod L': nets[L]} for L in nets}
R['nets_formula_holds_1_to_7'] = all(nets[L][1 % L] == formula(L) for L in nets)
R['nets_formula_8_to_12'] = {L: formula(L) for L in range(8, 13)}
R['e8_counts_by_half_square_1_to_7'] = [r(k) for k in range(1, 8)]
for L in range(1, 7):
    bowls.append({'level': L, 'bottom of the bowl, frame over level': str(Fr(-1, L * L)), 'bottom in frames': str(Fr(-1, L)),
                  'half-squares allowed': '%d mod %d' % (1 % L, L) if L > 1 else 'any',
                  'least frame': -1 if L == 1 else 0, 'things at the least frame': 1 if L == 1 else 240,
                  'half-square of the least tilt': '0' if L == 1 else str(Fr(1, L * L)),
                  'square of the least tilt': '0' if L == 1 else str(Fr(2, L * L)),
                  'roots at frames 0..4': [r(1 + L * n) for n in range(0, 5)],
                  'frame over level at frames 0..4': [str(Fr(n, L)) for n in range(0, 5)],
                  'half-square of the tilt at frames 0..4': [str(Fr(1 + L * n, L * L)) for n in range(0, 5)],
                  'nets': nets[L][1 % L]})
R['bowls'] = bowls
print('nets', {L: nets[L][1 % L] for L in nets}, R['nets_formula_holds_1_to_7'], round(time.time() - t0, 1))

# ================================================================ LEVEL THREE
L3 = {}
ck3 = cls(allv, 3)
zero3 = 0
info = {}
order = np.argsort(ck3, kind='stable')
sk = ck3[order]; bounds = np.flatnonzero(np.diff(sk)) + 1
groups = np.split(order, bounds)
kinds3 = Counter(); prof3 = defaultdict(Counter); rep3 = {}
for g in groups:
    hsg = H[g]; mn = int(hsg.min()); c = int(ck3[g[0]])
    p = tuple(int((hsg == k).sum()) for k in range(K + 1))
    key = (mn % 3, mn, int((hsg == mn).sum()))
    kinds3[key] += 1; prof3[key][p] += 1
    rep3.setdefault(key, []).append(g)
L3['classes_mod3_seen'] = len(groups)
L3['classes_mod3_by (half-square mod 3, least half-square, how many least)'] = {str(k): {'classes': v, 'members by half-square 0..7': [list(p) for p in prof3[k]]} for k, v in sorted(kinds3.items())}
print('mod 3 classes', len(groups), dict(kinds3))
# P10
L3['each class of half-square 2 mod 3 holds exactly one vector of half-square 2'] = (kinds3.get((2, 2, 1), 0) == 2160)
# the second kind: the nine
k2 = [key for key in kinds3 if key[0] == 1 and key[1] == 4]
assert len(k2) == 1
nines = []
rootsets = set()
simp_ok = True; diff_ok = True
for g in rep3[k2[0]]:
    nine = allv[g][H[g] == 4]
    Gm = pr(nine, nine)
    simp_ok &= bool((nine.sum(0) == 0).all() and (Gm[~np.eye(9, dtype=bool)] == -1).all() and (np.diag(Gm) == 8).all())
    rs = set()
    for a in range(9):
        for b in range(9):
            if a != b:
                dv = nine[a] - nine[b]
                if (dv % 3).any() or tuple((dv // 3).tolist()) not in RIDX: diff_ok = False
                else: rs.add(RIDX[tuple((dv // 3).tolist())])
    rootsets.add(frozenset(rs))
    nines.append(nine)
L3['second_kind'] = {'nets': len(nines), 'the nine add to nought, square 8 each, pair to -1 with each other': bool(simp_ok),
                     'the 72 differences are three times a root': bool(diff_ok),
                     'different sets of 72 roots': len(rootsets), 'roots in each set': sorted(set(len(s) for s in rootsets))}
# characters modulo 3
def char3(v):
    return Counter((pr(v, ROOTS)[0] % 3).tolist())
v2 = nines[0][0]
L3['roots_split_by_pairing_mod3'] = {'first kind (net of a root)': {int(k): int(v) for k, v in sorted(char3(A).items())},
                                     'second kind (net of a nine)': {int(k): int(v) for k, v in sorted(char3(v2).items())}}
res = (pr(v2, ROOTS)[0] % 3)
L3['second_kind_split_by_kind (pairing 0, 1, 2 mod 3)'] = {str(k): dict(Counter(KIND[i] for i in range(240) if res[i] == k)) for k in range(3)}
resA = (pr(A, ROOTS)[0] % 3)
# which classes modulo 3 cut whole kinds
cut3 = []
for g in groups:
    v = allv[g][np.argmin(H[g])]
    rr = pr(v, ROOTS)[0] % 3
    if not rr.any(): continue
    ok = True; sig = {}
    for k in KINDS:
        vals = set(int(rr[i]) for i in range(240) if KIND[i] == k)
        if len(vals) > 1: ok = False; break
        sig[k] = vals.pop()
    if ok: cut3.append({'least half-square': int(hh(v)[0]), 'half-square mod 3': int(hh(v)[0]) % 3, 'kinds by pairing mod 3': sig})
L3['classes_mod3_that_cut_whole_kinds'] = cut3
# counts per net by frame
first_g = next(g for g in rep3[(1, 1, 1)] if (allv[g][H[g] == 1] == A).all())
L3['net_counts_by_frame (half-square 1, 4, 7)'] = {'first kind': [int((H[first_g] == k).sum()) for k in (1, 4, 7)],
                                                   'second kind': [int((H[rep3[k2[0]][0]] == k).sum()) for k in (1, 4, 7)]}
L3['first_kind_frame_one_member_is_minus_twice_the_root'] = bool((allv[first_g][H[first_g] == 4] == -2 * A).all())
# inside a net at level three: pairing = 2 - half-square of the difference
def inside3(g):
    m = allv[g]; f = (H[g] - 1) // 3
    Pm = pr(m, m) - 3 * (f[:, None] + f[None, :])
    return {int(k): int(v) for k, v in sorted(Counter(Pm.ravel().tolist()).items(), reverse=True)}
L3['pairings_inside_one_net_frames_0_2'] = {'first kind': inside3(first_g), 'second kind': inside3(rep3[k2[0]][0])}

# a level-three root as a place plus a level-two root, by frames
def place_plus_two(z, n):
    out = Counter()
    for hx in range(0, K + 1):
        fx = hx - 1
        fy = n - fx
        hy = 1 + 2 * fy
        if hy < 0 or hy > K: continue
        y = z[None, :] - S[hx]
        c = int((hh(y) == hy).sum())
        if c: out[(fx, fy)] += c
    return out
vv = nines[0]
w7a = next(v for v in allv[first_g][H[first_g] == 7])
w7b = next(v for v in allv[rep3[k2[0]][0]][H[rep3[k2[0]][0]] == 7])
p3 = []
for name, z, n in (('first kind, frame 0: (a root, 3, 0)', A, 0), ('first kind, frame 1: (minus twice the root, 3, 1)', -2 * A, 1),
                   ('first kind, frame 2', w7a, 2), ('second kind, frame 1: one of the nine', vv[0], 1), ('second kind, frame 2', w7b, 2)):
    c = place_plus_two(z, n)
    p3.append({'root': name, 'ways': int(sum(c.values())), 'by (frame of the place, frame of the level-two root)': {str(k): v for k, v in sorted(c.items())}})
L3['root_as_place_plus_level_two_root'] = p3
for t in p3: print(t)
# pairing of a nine-member with the roots of E8 (what the 36 is made of)
L3['a_least_member_of_the_second_kind_pairs_with_the_240_roots'] = {int(k): int(v) for k, v in sorted(Counter(pr(vv[0], ROOTS)[0].tolist()).items())}
# a level-three root as three places
def three_places(z, n):
    tot = n + 3; cnt = Counter()
    for hx in range(0, tot + 1):
        for hy in range(0, tot + 1 - hx):
            hz = tot - hx - hy
            if max(hx, hy, hz) > K: continue
            c = 0
            X = S[hx]
            for i in range(0, len(X), 500):
                W = (z[None, None, :] - X[i:i + 500, None, :] - S[hy][None, :, :]).reshape(-1, 8)
                c += int((hh(W) == hz).sum())
            if c: cnt[tuple(sorted((hx - 1, hy - 1, hz - 1)))] += c
    return cnt
t3 = []
for name, z, n in (('first kind, frame 0', A, 0), ('second kind, frame 1', vv[0], 1)):
    c = three_places(z, n)
    t3.append({'root': name, 'ordered triples of places': int(sum(c.values())), 'by frames of the three (ordered counts)': {str(k): v for k, v in sorted(c.items())}})
L3['root_as_three_places'] = t3
for t in t3: print(t)
print('level three done', round(time.time() - t0, 1))

# ================================================================ WHAT IS NEW: pairings seen from the lowest things
def seen_from(x, L, n, M):
    out = Counter()
    for k in range(0, K + 1):
        if M == 0: break
        if (k - 1) % M: continue
        m = (k - 1) // M
        p = pr(x, S[k])[0] - (L * m + M * n)
        for a, b in Counter(p.tolist()).items(): out[int(a)] += b
    return out
new = {}
for nm, x, L, n in (('the nought place (level 1)', np.zeros(8, dtype=np.int64), 1, -1), ('a lowest level-two root', A, 2, 0),
                    ('a lowest level-three root, first kind', A, 3, 0), ('a lowest level-three root, second kind', vv[0], 3, 1)):
    row = {}
    for M in (1, 2, 3, 4):
        c = seen_from(x, L, n, M)
        top = max(c)
        row['roots of level %d' % M] = {'largest pairing': top, 'counts from the largest down (from E8 parts of half-square up to 7 only: whole for level 1, not for higher levels)': [c.get(top - i, 0) for i in range(6)]}
    new[nm] = row
R['pairings_seen_from_the_lowest'] = new
# same level: pairing = 2 - half-square of the difference of E8 parts; counts for a lowest level-two root
same2 = {}
for k in range(0, K + 1):
    w = S[k]
    y = A[None, :] - w
    same2[2 - k] = int(((hh(y) % 2) == 1).sum())
R['level_two_roots_seen_from_a_lowest_level_two_root (pairing: count)'] = same2
same3 = {}
for nm, x in (('first kind', A), ('second kind', vv[0])):
    same3[nm] = {2 - k: int((((hh(x[None, :] - S[k])) % 3) == 1).sum()) for k in range(0, K + 1)}
R['level_three_roots_seen_from_a_lowest_level_three_root (pairing: count)'] = same3
# light and inside vectors at level two and three by frame
R['light_and_inside_by_frame'] = {
    'level 2': [{'frame': n, 'roots': r(1 + 2 * n), 'light': r(2 * n), 'of the light, twice a light vector of level one': (r(n // 2) if n % 2 == 0 else 0),
                 'inside': sum(r(k) for k in range(0, 2 * n))} for n in range(0, 5)],
    'level 3': [{'frame': n, 'roots': r(1 + 3 * n), 'light': r(3 * n), 'of the light, three times a light vector of level one': (r(n // 3) if n % 3 == 0 else 0),
                 'inside': sum(r(k) for k in range(0, 3 * n))} for n in range(0, 5)]}
# ---- added after the first run (see lab notes, "slips"): three small counts, nothing else changed
# (a) the sixteen least members of the class modulo 2 whose odd half is matter, and of any even class
mc = R['matter_is_the_odd_half_of_a_class_mod_2']
if mc:
    mcl = int(cls(np.array(mc['a least member'], dtype=np.int64), 2)[0])
    six = allv[(ck == mcl) & (H == 2)]
    Gs = pr(six, six)
    L2['matter_class_sixteen_least_pairings'] = {int(k): int(v) for k, v in sorted(Counter(Gs.ravel().tolist()).items())}
    # each of the sixteen as a sum of two roots at right angles, by kinds
    ways = Counter()
    for i in range(240):
        y = six[0] - ROOTS[i]
        if tuple(y.tolist()) in RIDX and G[i, RIDX[tuple(y.tolist())]] == 0:
            ways[str(tuple(sorted((KIND[i], KIND[RIDX[tuple(y.tolist())]]))))] += 1
    L2['one_of_the_sixteen_as_two_roots_at_right_angles (ordered, by kinds)'] = dict(ways)
allsix = True
for c in allcls:
    if ctype2(int(c)) == 'even, not nought':
        m6 = allv[(ck == c) & (H == 2)]
        g6 = Counter(pr(m6, m6).ravel().tolist())
        allsix &= (g6 == Counter({0: 224, 4: 16, -4: 16}))
L2['every_even_class_least_sixteen_are_eight_axes_at_right_angles'] = bool(allsix)
# (b) the light nets of level three: classes of half-square 0 mod 3 with three least members
tri_ok = True; trisets = set()
for g in rep3[(0, 3, 3)]:
    t = allv[g][H[g] == 3]
    Gt = pr(t, t)
    tri_ok &= bool((t.sum(0) == 0).all() and (Gt[~np.eye(3, dtype=bool)] == -3).all())
    rs = set()
    for a in range(3):
        for b in range(3):
            if a != b:
                dv = t[a] - t[b]
                if (dv % 3).any() or tuple((dv // 3).tolist()) not in RIDX: tri_ok = False
                else: rs.add(RIDX[tuple((dv // 3).tolist())])
    trisets.add(frozenset(rs))
L3['light_nets (2240)'] = {'the three least add to nought and pair to -3; differences are three times a root': bool(tri_ok),
                           'different sets of six roots': len(trisets)}
# (c) first kind at frame two: the root plus three times each thing it meets
f2 = allv[first_g][H[first_g] == 7]
L3['first_kind_frame_two_is_root_plus_three_times_a_neighbour'] = bool(all(((v - A) % 3 == 0).all() and tuple(((v - A) // 3).tolist()) in RIDX
                                                                      and G[RIDX[tuple(A.tolist())], RIDX[tuple(((v - A) // 3).tolist())]] == -1 for v in f2))
R['level_two'] = L2; R['level_three'] = L3
R['seconds'] = round(time.time() - t0, 1)

def clean(o):
    if isinstance(o, dict): return {str(k): clean(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)): return [clean(v) for v in o]
    if isinstance(o, (np.integer,)): return int(o)
    if isinstance(o, (np.bool_,)): return bool(o)
    return o
json.dump(clean(R), open(os.path.join(os.path.dirname(__file__), 'results.json'), 'w'), indent=1, ensure_ascii=False)
print('done', R['seconds'])
