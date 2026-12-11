"""run1395: two alike things in half-steps. Exact. Run from the repo root:
  .venv/bin/python sims/run1395/run.py   (writes sims/run1395/results.json)
COPIED: setup_copied.py is sims/run1394/setup_copied.py unchanged. FIVE, FOUR, half_stack and the history loop are
retyped from sims/run1394/run.py. The web's ten-vectors are tower/stack.py's (as runs 1385, 1386 use them).
PUT IN: the nine mirrors, the stack and its base, the atlas's names, the matter sign, the five first, names read at
half-step 0; and that the nine mirrors act on the web with the tenth mirror left out of the step.
No mass, no measurements, no gates."""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, '.')
from setup_copied import *          # noqa
from setup_copied import F, Counter, defaultdict, itertools

OUT = {}
FIVE = [0, 7, 5, 2, 3]              # 0 is the closing node
FOUR = [8, 6, 4, 1]
D = stack.DELTA


def cls(k): return FIVE if k % 2 else FOUR          # the half that is step k (state k-1 -> state k)


def half_stack(nodes, v):
    for j in nodes: v = smir(j, v)
    return v


def neg9(v): return tuple(-a for a in v)
def add9(v, w): return tuple(a + b for a, b in zip(v, w))


# ---------------------------------------------------------------- histories, two-way
K = 300
ST = {}                              # ST[r][k] for k in -K..K : nine-vector of the thing that is (r, frame 0) at state 0
for r in R:
    d = {0: stack.of_pair(r, 0)}
    v = d[0]
    for k in range(1, K + 1):
        v = half_stack(cls(k), v); d[k] = v
    v = d[0]
    for k in range(0, -K, -1):       # state k-1 = step k applied to state k (a half is its own inverse)
        v = half_stack(cls(k), v); d[k - 1] = v
    ST[r] = d


def part(v): return stack.w_of(v)
def frm(v): return stack.frame_of(v)


HIST = {r: [(part(ST[r][k]), frm(ST[r][k])) for k in range(61)] for r in R}
fday = {r: HIST[r][60][1] for r in R}
assert all(HIST[r][60][0] == r for r in R)
T = (1, 0, 0, 3, 0, 2, 0, 1)
assert all(fday[r] == P(r, T) for r in R)
chk = {}
chk['frames a day: how many roots at each'] = dict(sorted(Counter(fday.values()).items()))


def nice(r):
    r = tuple(r)
    if r in CARRNAME: return CARRNAME[r]
    if ROW[r]['g'] == 'matter': return short(r)
    if ROW[r]['g'] == 'carriers': return ("colour's six" if ROW[r]['name'].startswith('colour') else 'the weak pair') + ' #%d' % IDX[r]
    return GN.get(ROW[r]['g'], ROW[r]['g']) + ' #%d' % IDX[r]


def kind(r):
    r = tuple(r)
    if ROW[r]['g'] == 'matter': return where(r)
    return grp(r)


def isroot(x): return tuple(x) in e8.ROOTSET


# ================================================================ 1. pairs through a day
sec = {}
# P1: pairing kept; the nine-vector sum is carried linearly
ok = True
import random
random.seed(1395)
sample = [(random.choice(R), random.choice(R)) for _ in range(4000)]
for a, b in sample:
    p = P(a, b)
    for k in (1, 2, 7, 30, 59, 60, -1, -8):
        if P(part(ST[a][k]), part(ST[b][k])) != p: ok = False
sec['pairing of two things kept at every half-step tried (4000 pairs, 8 half-steps)'] = ok
# all pairs at half-steps 1 and 2 (one of each half): exhaustive
sec['pairing kept by the five and by the four, all 57600 ordered pairs'] = all(
    P(part(ST[a][1]), part(ST[b][1])) == P(a, b) and P(part(ST[a][-1]), part(ST[b][-1])) == P(a, b) for a in R for b in R)
sec['pairs by pairing (ordered, of 57600)'] = dict(sorted(Counter(P(a, b) for a in R for b in R).items()))


def gap_hist(a, b, n=60):
    return [frm(ST[a][k]) - frm(ST[b][k]) for k in range(n + 1)]


def diff_hist(a, b, n=60):
    """the difference a - b followed as a thing: only if it is a root."""
    d = e8.sub(a, b)
    return [frm(ST[d][k]) for k in range(n + 1)]


# gap = frame of the difference followed as a thing, for all pairs one root apart
sec['gap of two things one root apart = frame of their difference followed as a thing (all 13440 ordered pairs, 61 half-steps)'] = all(
    gap_hist(a, b) == diff_hist(a, b) for a in R for b in R if P(a, b) == 1)

# (b) the same name in two copies
bsec = {}
for j, k in itertools.combinations(range(1, 5), 2):
    hs = {str(gap_hist(mat[(k, m, c)], mat[(j, m, c)])) for (m, c) in members}
    g = gap_hist(mat[(k, members[0][0], members[0][1])], mat[(j, members[0][0], members[0][1])])
    c = CARR[(j, k)]
    # how the two stand, half-step by half-step
    alike = Counter()
    for (m, cc) in members:
        a, b = mat[(j, m, cc)], mat[(k, m, cc)]
        for h in range(61):
            ya, yb = HIST[a][h][0], HIST[b][h][0]
            ra, rb = ROW[ya], ROW[yb]
            if ra['g'] == 'matter' and rb['g'] == 'matter' and ra['mem'] == rb['mem'] and ra['col'] == rb['col'] and copynum(ya)[1] == copynum(yb)[1] and copynum(ya)[0] != copynum(yb)[0]:
                alike[h] += 1
    bsec['copies %d and %d' % (j, k)] = {
        'one gap history for all sixteen names': len(hs) == 1,
        'the carrier (later copy less earlier) frames a day': fday[c],
        'gap (frame of copy %d thing less frame of copy %d thing) at half-steps 0..60' % (k, j): g,
        'largest gap in size inside the day': max(abs(x) for x in g),
        'half-steps of 0..60 at which the two stand in one frame': [h for h in range(61) if g[h] == 0],
        'half-steps at which all sixteen pairs stand again as one name in two copies (matter or mirror)': [h for h in range(61) if alike[h] == 16],
        'half-steps at which some but not all do: {half-step: how many of 16}': {h: alike[h] for h in range(61) if 0 < alike[h] < 16},
    }
sec['b: the same name in two copies'] = bsec
sec['b: no two things have one frame history; same name two copies never keep step (96 pairs)'] = all(
    fday[mat[(j, m, c)]] != fday[mat[(k, m, c)]] for j, k in itertools.combinations(range(1, 5), 2) for (m, c) in members)

# (c) same name at two frames, (d) a thing and its opposite
dl = stack.of_pair((0,) * 8, 1)
sec['c: the straight (one frame up, no E8 part) is kept by both halves'] = half_stack(FIVE, dl) == dl and half_stack(FOUR, dl) == dl
sec['d: a thing and its opposite: frames add to a constant at every half-step (all 240, -300..300)'] = all(
    add9(ST[r][k], ST[neg(r)][k]) == (0,) * 9 for r in R for k in range(-K, K + 1))
sec['d: gap of a thing and its opposite drifts by twice the frames a day'] = all(gap_hist(r, neg(r))[60] == 2 * fday[r] for r in R)

# (e) two members of one copy
esec = {}
for kcopy in range(1, 5):
    cnt = Counter(); drift = defaultdict(Counter); keep = Counter()
    for (m1, c1), (m2, c2) in itertools.combinations(members, 2):
        a, b = mat[(kcopy, m1, c1)], mat[(kcopy, m2, c2)]
        p = P(a, b); cnt[p] += 1
        drift[p][abs(fday[a] - fday[b])] += 1
        if fday[a] == fday[b]: keep[p] += 1
    esec['copy %d' % kcopy] = {'pairs by pairing': dict(cnt), 'drift a day in size, by pairing': {p: dict(sorted(v.items())) for p, v in drift.items()},
                               'pairs that keep step over the day (same frames a day), by pairing': dict(keep)}
sec['e: two members of one copy'] = esec
keepers = []
for kcopy in range(1, 5):
    for (m1, c1), (m2, c2) in itertools.combinations(members, 2):
        a, b = mat[(kcopy, m1, c1)], mat[(kcopy, m2, c2)]
        if fday[a] == fday[b]:
            d = e8.sub(a, b)
            keepers.append([short(a), short(b), P(a, b), nice(d) if isroot(d) else 'not a root (square %d)' % P(d, d),
                            'same staircase' if [x[1] for x in HIST[a]] == [x[1] for x in HIST[b]] else 'gap inside the day up to %d' % max(abs(x) for x in gap_hist(a, b))])
sec['e: the pairs of one copy that keep step over the day'] = keepers
sec['no two of the 240 have the same frame history'] = len({str([x[1] for x in HIST[r]]) for r in R}) == 240

# roots at rest: pairs one root apart whose difference is at rest
rest = [r for r in R if fday[r] == 0]
sec['roots at rest: kinds'] = dict(Counter(kind(r) for r in rest))
sec['ordered pairs one root apart: (drift a day in size): how many'] = dict(sorted(Counter(abs(fday[a] - fday[b]) for a in R for b in R if P(a, b) == 1).items()))
OUT['1_pairs'] = sec

# ---------------------------------------------------------------- the web: level-one roots under the nine
C10 = stack.C10


def web_of(x, l, n):
    v8 = n + l
    return tuple(x[i] + v8 * D[i] for i in range(8)) + (v8, l)


def wmir(j, v): return stack.mirror(C10, (j - 1) if j >= 1 else 8, v)     # j = 9 would be index 8: not used; tenth is index 9


def half_web(nodes, v):
    for j in nodes: v = wmir(j, v)
    return v


def wpair(v, w): return stack.form(C10, v, w)


def place(x):
    s = P(x, x); assert s % 2 == 0
    v = web_of(x, 1, (s - 2) // 2)
    assert wpair(v, v) == 2 and stack.nrm_formula(v) == 2
    return v


def follow_place(x, n=60, back=0):
    v = place(x); out = {0: v}
    for k in range(1, n + 1):
        v = half_web(cls(k), v); out[k] = v
    v = out[0]
    for k in range(0, -back, -1):
        v = half_web(cls(k), v); out[k - 1] = v
    return out


wsec = {}
# stack roots as ten-vectors move the same way
wsec['the nine on ten-vectors agree with the stack on level nought (240 roots, both halves)'] = all(
    half_web(h, stack.of_pair(r, 1) + (0,)) == half_stack(h, stack.of_pair(r, 1)) + (0,) for r in R for h in (FIVE, FOUR))
ZERO8 = (0,) * 8
O = follow_place(ZERO8, 120, 120)
wsec['the tenth root is the place of nought'] = O[0] == (0,) * 9 + (1,)
wsec['level kept by the nine (place of nought, 240 half-steps)'] = all(stack.level(v) == 1 for v in O.values())
orig = {k: stack.xpart(O[k]) for k in O}
wsec['where the run carries the place of nought: square of its E8 part at half-steps 0..60'] = [P(orig[k], orig[k]) for k in range(61)]
wsec['its frame (cost) at half-steps 0..60'] = [stack.frame10(O[k]) for k in range(61)]
wsec['after a day the place of nought is the place of'] = [list(orig[60]), 'T' if orig[60] == T else ('minus T' if orig[60] == neg(T) else 'other')]
wsec['place of nought stands at the place of a single root at half-steps (of -120..120)'] = [k for k in sorted(O) if P(orig[k], orig[k]) == 2]
wsec['which roots'] = {k: nice(orig[k]) for k in sorted(O) if P(orig[k], orig[k]) == 2}
wsec['place of nought back at nought at half-steps (of -120..120)'] = [k for k in sorted(O) if orig[k] == ZERO8]


def lvl1_summary(x, parts=None):
    H = follow_place(x, 120, 120)
    xs = {k: stack.xpart(H[k]) for k in H}
    cost = {k: stack.frame10(H[k]) for k in H}
    assert all(2 * cost[k] == P(xs[k], xs[k]) - 2 for k in H)
    # moves as a point: x_k = (linear part)(x) + origin_k ; cost against the carried tenth root is kept
    assert all(wpair(H[k], O[k]) == wpair(H[0], O[0]) for k in H)
    out = {'cost at 0': cost[0], 'cost over half-steps 0..60': [cost[k] for k in range(61)],
           'least cost in -120..120 and where': [min(cost.values()), [k for k in sorted(H) if cost[k] == min(cost.values())]],
           'at the place of a single root at': [k for k in sorted(H) if P(xs[k], xs[k]) == 2],
           'at the place of nought at': [k for k in sorted(H) if xs[k] == ZERO8],
           'cost at days -2..2': [cost[60 * d] for d in (-2, -1, 0, 1, 2)],
           'formula c0 + d <x,T> + 15 d^2 holds at days -2..2': all(cost[60 * d] == cost[0] + d * P(x, T) + 15 * d * d for d in (-2, -1, 0, 1, 2)),
           'x after a day is x + T': xs[60] == e8.add(x, T)}
    if parts:
        a, b = parts; p = P(a, b)
        out['both parts at frame 2 + pairing are at right angles to it, at every half-step -120..120'] = all(
            wpair(H[k], add9(ST[a][k], stack.of_pair(ZERO8, 2 + p)) + (0,)) == 0 and wpair(H[k], add9(ST[b][k], stack.of_pair(ZERO8, 2 + p)) + (0,)) == 0 for k in H)
        out['E8 part less the carried origin = sum of the two moved things, every half-step'] = all(
            e8.sub(xs[k], orig[k]) == e8.add(part(ST[a][k]), part(ST[b][k])) for k in H)
    return out


def brief(s):
    return {k: s[k] for k in s if k != 'cost over half-steps 0..60'}


EL = {k: mat[(k, 'e', '')] for k in range(1, 5)}
NU = {k: mat[(k, 'nu', '')] for k in range(1, 5)}
ex = {}
ex['a: electron of copy 1 twice'] = lvl1_summary(e8.scale(2, EL[1]), (EL[1], EL[1]))
ex['b: electron of copy 1 with electron of copy 2'] = lvl1_summary(e8.add(EL[1], EL[2]), (EL[1], EL[2]))
ex['b: electron of copy 3 with electron of copy 4'] = lvl1_summary(e8.add(EL[3], EL[4]), (EL[3], EL[4]))
ex['d: electron of copy 1 with its opposite (the place of nought)'] = lvl1_summary(ZERO8, (EL[1], neg(EL[1])))
ex['e: electron and neutrino of copy 1 (weak partners)'] = lvl1_summary(e8.add(EL[1], NU[1]), (EL[1], NU[1]))
U1 = mat[(1, 'u', 'first colour')]; U2 = mat[(1, 'u', 'second colour')]; DD = mat[(1, 'd', 'first colour')]
ex['e: up quark first and second colour, copy 1'] = lvl1_summary(e8.add(U1, U2), (U1, U2))
ex['a meeting: electron of copy 1 with the weak root that makes it a neutrino'] = lvl1_summary(NU[1], (EL[1], e8.sub(NU[1], EL[1])))
wsec['examples'] = ex
# classes: summary over all
allsum = {}
cA = Counter(); minA = Counter(); rootA = Counter(); zeroA = Counter()
for r in R:
    s = lvl1_summary(e8.scale(2, r))
    minA[(abs(fday[r]), s['least cost in -120..120 and where'][0])] += 1
    rootA[len(s['at the place of a single root at']) > 0] += 1; zeroA[len(s['at the place of nought at']) > 0] += 1
allsum['a: twice a root (240): (|f|, least cost): how many'] = {str(k): v for k, v in sorted(minA.items())}
allsum['a: ever at the place of a single root'] = dict(rootA); allsum['a: ever at the place of nought'] = dict(zeroA)
minB = Counter(); rootB = Counter(); zeroB = Counter()
for j, k in itertools.combinations(range(1, 5), 2):
    for (m, c) in members:
        s = lvl1_summary(e8.add(mat[(j, m, c)], mat[(k, m, c)]))
        minB[s['least cost in -120..120 and where'][0]] += 1
        rootB[len(s['at the place of a single root at']) > 0] += 1; zeroB[len(s['at the place of nought at']) > 0] += 1
allsum['b: same name in two copies (96): least cost: how many'] = dict(sorted(minB.items()))
allsum['b: ever at the place of a single root'] = dict(rootB); allsum['b: ever at the place of nought'] = dict(zeroB)
minE = defaultdict(Counter); rootE = defaultdict(Counter)
for (m1, c1), (m2, c2) in itertools.combinations(members, 2):
    a, b = mat[(1, m1, c1)], mat[(1, m2, c2)]
    s = lvl1_summary(e8.add(a, b))
    minE[P(a, b)][s['least cost in -120..120 and where'][0]] += 1
    rootE[P(a, b)][len(s['at the place of a single root at']) > 0] += 1
allsum['e: two members of copy 1 (120), by pairing: least cost: how many'] = {p: dict(sorted(v.items())) for p, v in minE.items()}
allsum['e: ever at the place of a single root, by pairing'] = {p: dict(v) for p, v in rootE.items()}
# places of single roots: the 240 places at square two, followed
minR = Counter()
for r in R:
    s = lvl1_summary(r)
    minR[(s['least cost in -120..120 and where'][0], len(s['at the place of nought at']) > 0)] += 1
allsum['places of single roots (240): (least cost, ever at nought): how many'] = {str(k): v for k, v in sorted(minR.items())}
wsec['all'] = allsum
# the other way: the tenth mirror coloured with the four
def half10(nodes, v, tenth):
    for j in nodes: v = wmir(j, v)
    if tenth: v = stack.mirror(C10, 9, v)
    return v
lev = []
vs = [stack.of_pair(r, 0) + (0,) for r in R]
for k in range(1, 9):
    vs = [half10(cls(k), v, k % 2 == 0) for v in vs]
    lev.append({'half-step': k, 'levels': dict(sorted(Counter(stack.level(v) for v in vs).items()))})
wsec['probe: the tenth mirror done with the four: levels of the 240 (frame 0) after each half-step'] = lev
OUT['1_web'] = wsec

# ================================================================ 2. exchange
sec = {}
E9 = {j: tuple(1 if i == ((j - 1) if j >= 1 else 8) else 0 for i in range(9)) for j in range(9)}
assert all(E9[j] == stack.of_pair(e8.node(j - 1), 0) for j in range(1, 9)) and E9[0] == stack.of_pair(e8.neg(TH), 1)
NODEPART = {j: part(E9[j]) for j in range(9)}; NODEFR = {j: frm(E9[j]) for j in range(9)}

def refl9(root9, v):
    c = stack.form(stack.C9, v, root9)
    return tuple(a - c * b for a, b in zip(v, root9))


window = range(-3, 4)
# refine: the actual step is the k with sign such that state k-1 and state k both stand; list the pair
def the_step(r, m):
    # the step k maps state k-1 to state k: the root stands as +-node j (class of k) at state k-1? class of k-1 differs; test directly
    out = []
    v0 = stack.of_pair(r, m)
    for k in range(-K + 2, K):
        a = add9(ST[r][k - 1], stack.of_pair(ZERO8, m)); b = add9(ST[r][k], stack.of_pair(ZERO8, m))
        if b == neg9(a) and any(a in (E9[j], neg9(E9[j])) for j in cls(k)):
            out.append(k)
    return out


cnt_steps = Counter()
for r in R:
    for m in window:
        cnt_steps[(fday[r] != 0, len(the_step(r, m)))] += 1
sec['(moving?, number of half-steps of the two-way run in which the single mirror in (r, m) is done): how many of 240 x 7'] = {str(k): v for k, v in sorted(cnt_steps.items())}
# the exchange of the same name in two copies
ex2 = {}
for j, k in itertools.combinations(range(1, 5), 2):
    c = CARR[(j, k)]
    row = {'carrier frames a day': fday[c]}
    row['is one of the nine, at which frame gap'] = [(nm, m) for m in window for jj, nm in ((7, 'node 7'), (8, 'node 8'), (0, 'closing')) if stack.of_pair(c, m) in (E9[jj], neg9(E9[jj]))]
    row['half-step of the run that exchanges the pair, by frame gap m (copy %d thing at frame n + m, copy %d thing at frame n)' % (k, j)] = {m: the_step(c, m) for m in window}
    # what the mirror in (c, 0) does
    mir = lambda v, c=c: refl9(stack.of_pair(c, 0), v)
    row['mirror in the carrier at gap 0: members of the two copies exchanged with names kept'] = all(
        mir(stack.of_pair(mat[(j, m_, c_)], 0)) == stack.of_pair(mat[(k, m_, c_)], 0) for (m_, c_) in members)
    img = [part(mir(stack.of_pair(r, 0))) for r in R]
    row['on the 240: kept, turned over, moved'] = [sum(1 for r, y in zip(R, img) if y == r), sum(1 for r, y in zip(R, img) if y == neg(r)), sum(1 for r, y in zip(R, img) if y not in (r, neg(r)))]
    row['kept members of the other two copies'] = all(mir(stack.of_pair(mat[(q, m_, c_)], 0)) == stack.of_pair(mat[(q, m_, c_)], 0) for q in range(1, 5) if q not in (j, k) for (m_, c_) in members)
    row['moved roots by kind'] = dict(Counter(kind(r) for r, y in zip(R, img) if y not in (r, neg(r))))
    row['charges kept on every root (colour, weak, hypercharge, charge)'] = all(
        (ROW[r]['c'], ROW[r]['w2'], ROW[r]['Y'], ROW[r]['Q']) == (ROW[y]['c'], ROW[y]['w2'], ROW[y]['Y'], ROW[y]['Q']) for r, y in zip(R, img))
    ex2['copies %d and %d' % (j, k)] = row
sec['exchange of the same name in two copies'] = ex2
# the same name at two frames: no element exchanges; shown by the invariant
sec['same name at two frames: the difference is a multiple of the straight, kept by all nine mirrors'] = all(smir(j, dl) == dl for j in range(9))
# colour, weak, node 5: the exchange mirror and its step at gap 0
others = {}
for label, a, b in (('same name, first and second colour (u, copy 1)', U1, U2), ('weak partners (u and d, first colour, copy 1)', U1, DD), ('weak partners (e and nu, copy 1)', NU[1], EL[1]),
                    ('u^c and d^c, first anticolour, copy 1', mat[(1, 'u^c', 'first anticolour')], mat[(1, 'd^c', 'first anticolour')])):
    d = e8.sub(a, b)
    others[label] = {'pairing': P(a, b), 'difference': nice(d) if isroot(d) else None, 'difference frames a day': fday.get(tuple(d)),
                     'step of the run that exchanges them, by frame gap': {m: the_step(tuple(d), m) for m in window} if isroot(d) else None}
sec['exchange of two alike in all but one label, other labels'] = others
# places per name per frame
tab = {}
for nmm in ('u', 'd', 'u^c', 'd^c', 'e', 'e^c', 'nu', 'nu^c'):
    cols = sorted({c for (m, c) in members if m == nmm})
    tab[nmm] = {'colours': len(cols), 'copies': 4, 'roots in one frame (matter side)': sum(1 for (kk, m, c) in mat if m == nmm), 'with the mirror side': 2 * sum(1 for (kk, m, c) in mat if m == nmm),
                'in one orbit of the four seats: three in a frame and one a frame on': len(cols) * 4}
sec['places per name per frame'] = tab
sec['each (name, colour, copy, side) is exactly one root'] = len(mat) == 64 and len(set(mat.values())) == 64
OUT['2_exchange'] = sec

# ================================================================ 3. meeting table
sec = {}
MAT64 = list(mat.items())


def colnum(c): return {'first': 1, 'second': 2, 'third': 3}.get(c.split(' ')[0]) if c else 0


rows = defaultdict(Counter); sums = defaultdict(Counter); diffs = defaultdict(Counter)
WEAKP = {('u', 'd'), ('d', 'u'), ('e', 'nu'), ('nu', 'e')}
N5P = {('u^c', 'd^c'), ('d^c', 'u^c'), ('e^c', 'nu^c'), ('nu^c', 'e^c')}
CONJ = {('u', 'u^c'), ('d', 'd^c'), ('e', 'e^c'), ('nu', 'nu^c')}
for (k1, m1, c1), a in MAT64:
    for (k2, m2, c2), b in MAT64:
        if a == b: continue
        lab = None
        if k1 == k2 and m1 == m2 and c1 != c2: lab = 'colour only (same name, same copy)'
        elif k1 != k2 and m1 == m2 and c1 == c2: lab = 'copy only (same name and colour)'
        elif k1 == k2 and (m1, m2) in WEAKP and colnum(c1) == colnum(c2): lab = 'weak label only (u with d, e with nu; same copy, same colour)'
        elif k1 == k2 and (m1, m2) in N5P and colnum(c1) == colnum(c2): lab = 'u^c with d^c, e^c with nu^c (same copy, same anticolour)'
        elif k1 == k2 and (m1, m2) in CONJ and colnum(c1) == colnum(c2): lab = 'a member with its conjugate name (u with u^c ..., same copy, same colour number)'
        elif k1 != k2 and m1 == m2 and c1 != c2: lab = 'copy and colour (same name)'
        elif k1 != k2 and (m1, m2) in WEAKP and colnum(c1) == colnum(c2): lab = 'copy and weak label'
        if lab is None: continue
        p = P(a, b); rows[lab][p] += 1
        s = e8.add(a, b); d = e8.sub(a, b)
        if isroot(s): sums[lab][kind(s)] += 1
        if isroot(d): diffs[lab][kind(d)] += 1
sec['matter with matter, ordered pairs: {kind of pair: {pairing: how many}}'] = {k: dict(v) for k, v in rows.items()}
sec['where the sum is a root: its kind'] = {k: dict(v) for k, v in sums.items()}
sec['where the difference is a root: its kind'] = {k: dict(v) for k, v in diffs.items()}
# the five's pair
fp = Counter(); fps = Counter()
for (k1, m1, c1), a in MAT64:
    y = part(ST[a][1])
    fp[P(a, y)] += 1
    s = e8.add(a, y)
    fps[kind(s) if isroot(s) else 'square %d' % P(s, s)] += 1
sec['a member and what the five makes of it: pairing'] = dict(fp); sec['their sum'] = dict(fps)
# a member with mirror members
mm = defaultdict(Counter)
for (k1, m1, c1), a in MAT64:
    for (k2, m2, c2), b0 in MAT64:
        b = neg(b0)
        lab = 'the opposite' if a == b0 else ('mirror of the same name, another copy' if (m1, c1) == (m2, c2) else ('mirror of another member of its copy' if k1 == k2 else 'mirror of another name in another copy'))
        mm[lab][P(a, b)] += 1
sec['matter with mirror matter: {kind: {pairing: how many}}'] = {k: dict(v) for k, v in mm.items()}
# the 56 at pairing one of each name: the difference by kind = the labels a thing has
lab56 = {}
for nmm, cc in (('u', 'first colour'), ('d', 'first colour'), ('u^c', 'first anticolour'), ('d^c', 'first anticolour'), ('e', ''), ('e^c', ''), ('nu', ''), ('nu^c', '')):
    row = {}
    for kc in (1, 4):
        a = mat[(kc, nmm, cc)]
        row['copy %d: (the other is, the difference is): how many' % kc] = {str(k): v for k, v in sorted(Counter((kind(b), kind(e8.sub(a, b))) for b in R if P(a, b) == 1).items())}
        row['copy %d: by pairing with all 240' % kc] = dict(sorted(Counter(P(a, b) for b in R).items()))
    lab56[nmm] = row
sec['the 56 roots one label away from a member'] = lab56
# general statements over all 240
sec['pairing 1 iff the difference is a root; pairing -1 iff the sum is a root (all pairs)'] = all(
    (P(a, b) == 1) == isroot(e8.sub(a, b)) and (P(a, b) == -1) == isroot(e8.add(a, b)) for a in R for b in R)
sec['a meets b iff a is one root away from the opposite of b'] = all((P(a, b) == -1) == (P(a, neg(b)) == 1) for a in R for b in R)
OUT['3_meeting'] = sec

# ================================================================ 4. the there-and-back and a pair
sec = {}
# one-to-one
S5 = {half_stack(FIVE, stack.of_pair(r, n)) for r in R for n in range(-3, 4)}
S4 = {half_stack(FOUR, stack.of_pair(r, n)) for r in R for n in range(-3, 4)}
sec['each half is one-to-one on stack roots (240 x 7 frames give 1680 different images)'] = [len(S5), len(S4)]
sec['each half sends stack roots to stack roots'] = all(isroot(part(v)) for v in S5 | S4)
# a thing and its opposite exchange places
opp = {}
for r in R:
    if fday[r] == 0: continue
    per = next(k for k in range(2, 61, 2) if HIST[r][k][0] == r)
    m = [k for k in range(1, per) if HIST[r][k][0] == neg(r)]
    opp[r] = (per, m[0], HIST[r][m[0]][1])
okx = True
for r, (per, m, n) in opp.items():
    a0 = stack.of_pair(r, 0); b0 = stack.of_pair(neg(r), n)
    am = ST[r][m]; bm = add9(ST[neg(r)][m], stack.of_pair(ZERO8, n))
    okx &= (am == b0 and bm == a0)
sec['a thing and its opposite set n frames on (n its frame when it stands as its own opposite) have exchanged places at that odd half-step: all 212 moving'] = okx
sec['(|f|, round, half-step of the exchange, frames apart): how many'] = {str(k): v for k, v in sorted(Counter((abs(fday[r]), per, m, n) for r, (per, m, n) in opp.items()).items())}
sec['examples'] = {nice(r): {'round': opp[r][0], 'exchange with its opposite at half-step': opp[r][1], 'the opposite set this many frames on': opp[r][2]} for r in (EL[1], NU[1], U1, e8.node(3), CARR[(1, 2)], EL[4]) if r in opp}
sec['of the examples asked, at rest'] = [nice(r) for r in (EL[1], NU[1], U1, e8.node(3), CARR[(1, 2)], EL[4]) if r not in opp]
# does one stand where the other stood: b on a's track
def track(a, b):
    """half-steps j in 1..59 at which a stands as b's E8 part, with the frame it has there."""
    return [(j, HIST[a][j][1]) for j in range(1, 60) if HIST[a][j][0] == b]


tr = {}
cntb = Counter(); exb = []
for j_, k_ in itertools.combinations(range(1, 5), 2):
    for (m_, c_) in members:
        a, b = mat[(j_, m_, c_)], mat[(k_, m_, c_)]
        t1, t2 = track(a, b), track(b, a)
        cntb[(len(t1) > 0, len(t2) > 0)] += 1
        if t1 or t2: exb.append([short(a), short(b), t1[:3], t2[:3]])
tr['same name in two copies (96): (a comes to stand as b within the day, b as a): how many'] = {str(k): v for k, v in cntb.items()}
tr['which, with (half-step, frame) of the first times'] = exb
cntw = Counter(); exw = []
for kc in range(1, 5):
    for (m1, c1) in members:
        for (m2, c2) in members:
            if (m1, m2) in (('u', 'd'), ('nu', 'e')) and colnum(c1) == colnum(c2):
                a, b = mat[(kc, m1, c1)], mat[(kc, m2, c2)]
                t1, t2 = track(a, b), track(b, a)
                cntw[(len(t1) > 0, len(t2) > 0)] += 1
                if t1 or t2: exw.append([short(a), short(b), t1[:3], t2[:3]])
tr['weak partners in one copy (16): on one track'] = {str(k): v for k, v in cntw.items()}; tr['which (weak)'] = exw
# the five's pair: exchanged at once
tr['the five exchanges every member with its partner (64 members; frame gap as the five gives it)'] = all(
    half_stack(FIVE, ST[a][1]) == ST[a][0] and ROW[part(ST[a][1])]['g'] == 'matter' for a in mat.values())
tr['the five: pairs of things exchanged (two-cycles), kept, turned over (of 240 E8 parts)'] = [sum(1 for r in R if part(ST[r][1]) not in (r, neg(r))) // 2, sum(1 for r in R if part(ST[r][1]) == r), sum(1 for r in R if part(ST[r][1]) == neg(r))]
tr['the four: pairs exchanged, kept, turned over'] = [sum(1 for r in R if part(ST[r][-1]) not in (r, neg(r))) // 2, sum(1 for r in R if part(ST[r][-1]) == r), sum(1 for r in R if part(ST[r][-1]) == neg(r))]
tr['pairing of a thing with what a half makes of it: the five'] = dict(sorted(Counter(P(r, part(ST[r][1])) for r in R).items()))
tr['the four'] = dict(sorted(Counter(P(r, part(ST[r][-1])) for r in R).items()))
# all pairs of the 240: on one track
sameround = Counter()
for a in R:
    onr = {HIST[a][j][0] for j in range(60)}
    for b in R:
        if b != a and b in onr: sameround[P(a, b)] += 1
tr['ordered pairs of different things on one round, by pairing'] = dict(sorted(sameround.items()))
sec['tracks'] = tr
# closest approach of same name in two copies: frames equal while standing as different roots: in section 1
OUT['4_there_and_back'] = sec

# ================================================================ 5. places and what two places share
sec = {}
vecs = {}
for a in R:
    for b in R:
        x = e8.add(a, b); vecs.setdefault(x, P(x, x))
cl = defaultdict(Counter)
for x, s in vecs.items():
    if s == 0: continue
    cl[s][sum(1 for r in R if P(x, r) == 0)] += 1
sec['vectors that are sums of two roots: {square: {roots at right angles: how many vectors}}'] = {s: dict(v) for s, v in sorted(cl.items())}
sec['two places a vector d apart share exactly the stack roots at right angles to d (same root, same frame): checked on 300 pairs of places'] = all(
    sum(1 for r in R if P(x, r) == P(y, r)) == sum(1 for r in R if P(e8.sub(x, y), r) == 0)
    for x, y in [(random.choice(list(vecs)), random.choice(list(vecs))) for _ in range(300)])
# a place's own frame: the root r at frame <x, r>; the place of r reads r itself at frame 2
sec['the place of a root r holds r at frame 2, its opposite at frame -2, 56 at frame 1, 126 at frame 0, 56 at frame -1'] = dict(sorted(Counter(P(EL[1], r) for r in R).items()))
OUT['5_places'] = sec
OUT['0_checks'] = chk


# ================================================================ APPENDED (third execution; the first crashed, the second was complete)
sec = {}
# (i) the tenth mirror with the four, sixty half-steps
vs = [stack.of_pair(r, 0) + (0,) for r in R]; mx = []
for k in range(1, 61):
    vs = [half10(cls(k), v, k % 2 == 0) for v in vs]
    mx.append(max(abs(stack.level(v)) for v in vs))
sec['tenth mirror with the four: largest level in size among the 240 after half-steps 1..60'] = mx
sec['all still roots of the web (square two)'] = all(wpair(v, v) == 2 for v in vs)
# (ii) the five's pairs by name
fv = defaultdict(Counter)
for (k1, m1, c1), a in MAT64:
    y = part(ST[a][1]); fv[P(a, y)]['%s -> %s' % (m1, ROW[y]['mem'])] += 1
sec['a member and what the five makes of it, by pairing: names'] = {p_: dict(v) for p_, v in fv.items()}
sec['the sixteen pairs the five exchanges at pairing one'] = sorted({tuple(sorted((nice(r), nice(part(ST[r][1]))))) for r in R if P(r, part(ST[r][1])) == 1})
sec['the 64 the four exchanges at pairing one: kinds'] = {str(k_): v_ for k_, v_ in Counter(tuple(sorted((kind(r), kind(part(ST[r][-1]))))) for r in R if P(r, part(ST[r][-1])) == 1).items()}
# (iii) every odd count of half-steps is its own inverse on the stack: a pairing-off
inv = True; dist = {}
for k in range(1, 60, 2):
    for r in R:
        y, n = part(ST[r][k]), frm(ST[r][k])
        if add9(ST[y][k], stack.of_pair(ZERO8, n)) != stack.of_pair(r, 0): inv = False
    dist[k] = dict(sorted(Counter(P(r, part(ST[r][k])) for r in R).items()))
sec['after every odd count of half-steps (1..59) the map from the start is its own inverse on stack roots'] = inv
sec['pairing of a thing with the thing it has changed places with, after k half-steps: the patterns and the k'] = {str(pat): [k for k in dist if str(dist[k]) == pat] for pat in sorted({str(v) for v in dist.values()})}
same_name_swaps = {}
for k in range(1, 60, 2):
    hit = []
    for (k1, m1, c1), a in MAT64:
        y, n = part(ST[a][k]), frm(ST[a][k])
        if ROW[y]['g'] == 'matter' and not copynum(y)[1] and ROW[y]['mem'] == m1 and (ROW[y]['col'] or '') == c1 and copynum(y)[0] != k1 and k1 < copynum(y)[0]:
            hit.append('%s: copy %d with copy %d, %+d frames' % (m1 + ('(' + c1 + ')' if c1 else ''), k1, copynum(y)[0], n))
    if hit: same_name_swaps[k] = hit
sec['odd half-step counts at which a member has changed places with its own name in another copy'] = same_name_swaps
# (iv) twice a root at the place of a single root
okc = True; whenc = Counter()
for r in R:
    H = follow_place(e8.scale(2, r), 120, 120)
    for k in H:
        x = stack.xpart(H[k])
        if P(x, x) == 2:
            whenc[k] += 1
            if not (part(ST[r][k]) == neg(orig[k]) and x == neg(orig[k])): okc = False
sec['twice a root stands at the place of a single root exactly where the thing stands as the opposite of where the tenth root has been carried'] = okc
sec['half-steps at which that happens: how many roots'] = dict(sorted(whenc.items()))
# (v) over the 256 cuts: do the labels' carriers ever rest
allmove = Counter(); restkinds = Counter()
colour6 = [r for r in R if ROW[r]['g'] == 'carriers' and ROW[r]['name'].startswith('colour')]
weak2 = [r for r in R if ROW[r]['g'] == 'carriers' and not ROW[r]['name'].startswith('colour')]
n5 = e8.node(4)
for o in ALL:
    To = translation(topo(o))
    allmove['carriers between copies all move'] += all(P(c, To) != 0 for c in CARR.values())
    allmove["colour's six all move"] += all(P(c, To) != 0 for c in colour6)
    allmove['the weak pair moves'] += all(P(c, To) != 0 for c in weak2)
    allmove["node 5's root moves"] += (P(n5, To) != 0)
    restkinds[str(dict(sorted(Counter(grp(r) for r in R if P(r, To) == 0).items())))] += 1
sec['over the 256 cuts: in how many'] = dict(allmove)
sec['over the 256 cuts: kinds of the 28 at rest: {pattern: how many cuts}'] = dict(restkinds)
OUT['6_appended'] = sec


# (vi) APPENDED (fourth execution): the step that exchanges, as a straight line in the frame gap
lin_ok = True; par = Counter()
for r in R:
    if fday[r] == 0: continue
    ks = {m: the_step(r, m)[0] for m in window}
    for m in list(window)[:-1]:
        if (ks[m + 1] - ks[m]) * fday[r] != -60: lin_ok = False
    par[(fday[r] > 0, ks[0] % 2 == 0)] += 1
OUT['6_appended']['the half-step whose mirror is in (r, m) moves by exactly minus sixty over the frames a day for each frame of gap (212 roots, gaps -3..3)'] = lin_ok
OUT['6_appended']['(frames a day above nought, the step is a four-half): how many roots'] = {str(k_): v_ for k_, v_ in par.items()}

json.dump(OUT, open('sims/run1395/results.json', 'w'), indent=1, default=str)
print('done', len(json.dumps(OUT, default=str)))
