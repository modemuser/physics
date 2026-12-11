# Run 1958. Which combinations of roots occupy all four links of E12's space-time?
# Machine side for the day sums; E12's four null links as a lattice. Exact integers. Uses src/python/physics/ and run 1957's definition:
#   frame(alpha) = (f(C4^i alpha))_(i=0..3) = (<alpha, b_i>),  b_i = C4^(-i) b;  a link is occupied where the entry is not 0.
# Two extensions to a set S of roots:
#   SUM:   frame(S) = sum of the frames = frame of the summed vector (the map is linear); occupied where the sum is not 0.
#   UNION: a link is occupied if any member occupies it.
import os, sys, itertools
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..'))
from collections import Counter, defaultdict
import numpy as np
from physics import e8, tick, labels, frame

ROOTS = e8.ROOTS
N = len(ROOTS)
OUT = []


def say(*a):
    s = ' '.join(str(x) for x in a).replace('np.int64(', '').replace('np.True_', 'True').replace('np.False_', 'False')
    import re
    s = re.sub(r'(-?\d+)\)(?=[,)\]])', r'\1', s) if 'np.int64' in ' '.join(str(x) for x in a) else s
    OUT.append(s)
    print(s)


def tab(title, counter, key=None):
    say(title)
    for k, v in sorted(counter.items(), key=key or (lambda kv: str(kv[0]))):
        say('   ', k, ':', v)


# ---------------------------------------------------------------- data on the 240 roots
def frames_for(order=tick.STANDARD_ORDER, four='C4'):
    """240 x 4 integer array of frames. four='C4': the turn of four s_0 s_8 s_7 (run 1957). four='latch': the latch's four
    (alpha, s_1 alpha, s_1 s_2 alpha, s_2 alpha), an alternative four used only in the hostile check."""
    b = tick.day_vector(order)
    if four == 'C4':
        return np.array([[e8.inner(x, b) for x in tick.generations(r)] for r in ROOTS], dtype=np.int64)
    S = e8.S
    return np.array([[e8.inner(x, b) for x in (r, e8.act(S[1], r), e8.act(S[1] @ S[2], r), e8.act(S[2], r))] for r in ROOTS],
                    dtype=np.int64)


def ripple3_for(order=tick.STANDARD_ORDER):
    """CRY-1561's ripple of three, as two integers: (A0 - A1, A1 - A2), A_r the sum of the bits on ticks = r mod 3. Linear."""
    out = []
    for r in ROOTS:
        g = tick.bits(r, order)
        A = [sum(g[t] for t in range(30) if t % 3 == k) for k in range(3)]
        out.append((A[0] - A[1], A[1] - A[2]))
    return np.array(out, dtype=np.int64)


FR = frames_for()
OLD = [labels.old_label(r) for r in ROOTS]
TF = [labels.tick_frame_label(r) for r in ROOTS]
COL = np.array([l.colour for l in OLD], dtype=np.int64)                 # old colour (p_1, p_3); additive
RIP = ripple3_for()                                                       # tick's-frame colour, read from the bits; additive
R8 = np.array(ROOTS, dtype=np.int64)
NL = (FR != 0).sum(1)                                                     # links occupied
QK = ('u', 'd', 'u^c', 'd^c', '-u', '-d', '-u^c', '-d^c')
ISQ = np.array([l.kind in QK for l in OLD])
TRIP = np.array([t.colour in ('3', '3b') and t.kind != 'X' for t in TF])  # tick's-frame quarks (triplets but the X)
CNAME = {(1, 0): 'c1', (-1, 1): 'c2', (0, -1): 'c3', (-1, 0): 'c1b', (1, -1): 'c2b', (0, 1): 'c3b', (0, 0): '0'}
cname = lambda l: CNAME.get(tuple(l.colour), str(tuple(l.colour)))

# check: ripple of three vanishes exactly on tick's-frame colour weight zero (CRY-1561: 72 roots)
assert sum(1 for i in range(N) if not RIP[i].any()) == 72
assert all((not RIP[i].any()) == (TF[i].colour == '1' or TF[i].kind in ('W', 'nu^c/singlet')) for i in range(N))

say('=== 0. Reproduction of CRY-1621 ===')
say('roots by number of links occupied:', dict(sorted(Counter(NL.tolist()).items())))
assert dict(Counter(NL.tolist())) == {4: 146, 3: 80, 2: 12, 0: 2}
say('roots with a zero day sum on link i (i = 0..3):', [(FR[:, i] == 0).sum() for i in range(4)],
    '; 4 x 28 = 112 = 80 + 2 x 12 + 4 x 2')
say('STRUCTURE: link i is empty for alpha iff <alpha, b_i> = 0, b_i = C4^(-i) b: iff the generation C4^i alpha has day sum 0.')
say('  in the tick\'s frame Y = -f/6, so the roots with link 0 empty are the 28 of hypercharge zero:',
    dict(Counter(TF[i].kind for i in range(N) if FR[i, 0] == 0)))
say('  old labels of the roots with link 0 empty:', dict(Counter(OLD[i].kind for i in range(N) if FR[i, 0] == 0)))

say('')
say('=== 1. The 80 roots on three links (old labels; tick\'s-frame kind beside) ===')
say('root | old kind, generation, colour | tick\'s-frame kind, colour | frame | missing link | day sum f | own time T')
flat = [i for i in range(N) if NL[i] == 3]
miss = {i: int(np.where(FR[i] == 0)[0][0]) for i in flat}
for i in sorted(flat, key=lambda i: (OLD[i].kind, str(OLD[i].generation), cname(OLD[i]))):
    say(ROOTS[i], '|', OLD[i].kind, OLD[i].generation, cname(OLD[i]), '|', TF[i].kind, TF[i].colour, '|', tuple(FR[i]), '|',
        miss[i], '|', int(FR[i, 0]), '|', int(FR[i].sum()))

say('')
say('=== 2. Missing link x colour x generation x kind (old labels) ===')
t2 = defaultdict(dict)
for i in flat:
    t2[(OLD[i].kind, cname(OLD[i]))][OLD[i].generation] = miss[i]
say('kind, colour : {generation: missing link}   (matter roots)')
for k, v in sorted(t2.items(), key=lambda kv: str(kv[0])):
    if None not in v:
        say('   ', k, ':', dict(sorted(v.items(), key=lambda kv: abs(kv[0]))))
tab('non-matter flat roots: (kind, colour, missing link) : count',
    Counter((OLD[i].kind, cname(OLD[i]), miss[i]) for i in flat if OLD[i].generation is None))
tab('matter: (missing link, |generation|) : count', Counter((miss[i], abs(OLD[i].generation)) for i in flat if OLD[i].generation))
tab('matter: (missing link, colour) : count', Counter((miss[i], cname(OLD[i])) for i in flat if OLD[i].generation))
tab('matter: (|generation| + missing link) mod 4, by sign of generation : count',
    Counter(((abs(OLD[i].generation) + miss[i]) % 4, 'particle' if OLD[i].generation > 0 else 'opposite') for i in flat if OLD[i].generation))
say('which colours of each quark kind are flat (old labels; all four generations of a kind-and-colour are flat together,')
say('since the generations\' frames are cyclic shifts of one another):')
kc = defaultdict(dict)
for i in range(N):
    if ISQ[i] and abs(OLD[i].generation) == 1:
        kc[OLD[i].kind][cname(OLD[i])] = (int(NL[i]), int(FR[i].sum()), int(FR[i].min()))
for k in QK:
    say('   ', k, ': colour -> (links, own time T, ladder foot F):', dict(sorted(kc[k].items())))
say('leptons, generation 1 or -1: kind -> (links, T, F):',
    {OLD[i].kind: (int(NL[i]), int(FR[i].sum()), int(FR[i].min())) for i in range(N)
     if OLD[i].generation in (1, -1) and not ISQ[i]})
tab('tick\'s-frame labels: (kind, colour, links) : count over all 240', Counter((TF[i].kind, TF[i].colour, int(NL[i])) for i in range(N)))
tab('tick\'s-frame: flat roots (kind, missing link) : count', Counter((TF[i].kind, miss[i]) for i in flat))


# ---------------------------------------------------------------- combinations
def occ_sum(idx, F=None):
    F = FR if F is None else F
    return int((F[list(idx)].sum(0) != 0).sum())


def occ_union(idx, F=None):
    F = FR if F is None else F
    return int(((F[list(idx)] != 0).any(0)).sum())


def cl_old(idx):
    return not COL[list(idx)].sum(0).any()


def cl_rip(idx, R=None):
    R = RIP if R is None else R
    return not R[list(idx)].sum(0).any()


say('')
say('=== 3a. All 28680 pairs of different roots ===')
IDX = {r: i for i, r in enumerate(ROOTS)}
pc = Counter(); pcr = Counter(); cross = Counter(); crossr = Counter()
for a, b in itertools.combinations(range(N), 2):
    s = tuple((R8[a] + R8[b]).tolist())
    rel = 'sum zero' if not any(s) else 'sum a root' if s in IDX else 'other'
    key = (int(NL[a]), int(NL[b])) if NL[a] >= NL[b] else (int(NL[b]), int(NL[a]))
    u, m = occ_union((a, b)), occ_sum((a, b))
    co, cr = cl_old((a, b)), cl_rip((a, b))
    pc[(key, 'union', u, 'sum', m)] += 1
    if rel != 'other':
        pcr[(rel, key, 'union', u, 'sum', m)] += 1
    for nm, v in (('SUM fills four', m == 4), ('UNION fills four', u == 4)):
        cross[(nm, v, 'old colourless', co)] += 1
        cross[(nm, v, 'no ripple of three', cr)] += 1
        if rel != 'other':
            crossr[(rel, nm, v, 'old colourless', co)] += 1
            crossr[(rel, nm, v, 'no ripple of three', cr)] += 1
tab('((links of a, links of b), union, sum) : count', pc)
tab('all pairs: fills four against colourless : count', cross)
tab('pairs whose sum is a root (6720) or zero (120): (relation, (links a, links b), union, sum) : count', pcr)
tab('pairs whose sum is a root or zero: fills four against colourless : count', crossr)

# when the sum of two roots is a root, the SUM rule is just the links of that root:
say('(when a + b is a root the SUM frame is that root\'s frame; when a + b = 0 it is empty)')


def contingency(sets, label, rule_names=('SUM', 'UNION')):
    c = Counter()
    for idx in sets:
        m, u = occ_sum(idx), occ_union(idx)
        c[('SUM links', m, 'old colourless', cl_old(idx))] += 1
        c[('UNION links', u, 'old colourless', cl_old(idx))] += 1
    tab(label, c)
    return c


say('')
say('=== 3b / P2, P3. Pairs of quarks, old labels (96 quark roots: 8 kinds x 4 generations x 3 colours) ===')
Q = [i for i in range(N) if ISQ[i]]
qpairs = list(itertools.combinations(Q, 2))
say('pairs of quark roots:', len(qpairs))
contingency(qpairs, 'quark pairs: links against old colourless : count')
c = Counter()
for a, b in qpairs:
    if cl_old((a, b)):
        s = R8[a] + R8[b]
        rel = 'b = -a' if not s.any() else 'same |generation|' if abs(OLD[a].generation) == abs(OLD[b].generation) else 'different generation'
        c[(rel, 'SUM fills four', occ_sum((a, b)) == 4, 'UNION fills four', occ_union((a, b)) == 4)] += 1
tab('colourless quark pairs (meson-like), by relation : count', c)
c = Counter()
for a, b in qpairs:
    if cl_old((a, b)) and (R8[a] + R8[b]).any():
        c[(tuple(sorted((int(NL[a]), int(NL[b])))), 'SUM links', occ_sum((a, b)))] += 1
tab('colourless quark pairs, b not -a: (links of the two, SUM links) : count', c)
c = Counter()
for a, b in qpairs:
    if cl_old((a, b)) and (R8[a] + R8[b]).any():
        T = int(FR[[a, b]].sum())
        c[('own time T of the pair', T, 'SUM links', occ_sum((a, b)))] += 1
tab('colourless quark pairs, b not -a: (T, SUM links) : count', c, key=lambda kv: (kv[0][1], kv[0][3]))

fr_ = lambda a, b: '%d of %d = %.1f%%' % (a, b, 100.0 * a / b)
pq = Counter((cl_old(i), occ_sum(i) == 4, occ_union(i) == 4) for i in qpairs)
say('quark pairs filling four, SUM: colourless', fr_(pq[(True, True, True)] + pq[(True, True, False)], sum(v for k, v in pq.items() if k[0])),
    '; coloured', fr_(pq[(False, True, True)] + pq[(False, True, False)], sum(v for k, v in pq.items() if not k[0])))
say('quark pairs filling four, UNION: colourless', fr_(sum(v for k, v in pq.items() if k[0] and k[2]), sum(v for k, v in pq.items() if k[0])),
    '; coloured', fr_(sum(v for k, v in pq.items() if not k[0] and k[2]), sum(v for k, v in pq.items() if not k[0])))
say('')
say('=== 3c / P1, P3. Triples of quarks, old labels: all C(96,3) = 142880 ===')
qtr = list(itertools.combinations(Q, 3))
ct = contingency(qtr, 'quark triples: links against old colourless : count')
c = Counter()
for idx in qtr:
    if cl_old(idx):
        gens = {abs(OLD[i].generation) for i in idx}
        kinds = {OLD[i].kind for i in idx}
        c[('one kind' if len(kinds) == 1 else 'mixed kinds', 'one generation' if len(gens) == 1 else 'mixed generations',
           'SUM links', occ_sum(idx), 'UNION links', occ_union(idx))] += 1
tab('colourless quark triples (baryon-like): (kinds, generations, SUM links, UNION links) : count', c)
say('the three colours of one kind in one generation (32 triples): kind, generation: frames of the three colours -> sum')
c = Counter()
for k in QK:
    for g in (1, 2, 3, 4):
        idx = [i for i in Q if OLD[i].kind == k and abs(OLD[i].generation) == g]
        assert len(idx) == 3 and cl_old(idx)
        c[(k, 'SUM links', occ_sum(idx), 'UNION links', occ_union(idx), 'links of the three', tuple(sorted(int(NL[i]) for i in idx)),
           'T', int(FR[idx].sum()))] += 1
        if g == 1:
            say('   ', k, g, [tuple(FR[i]) for i in idx], '->', tuple(FR[idx].sum(0)))
tab('three colours of one kind, one generation: count over the four generations', c)
say('quark triples filling four, SUM: colourless', fr_(ct[('SUM links', 4, 'old colourless', True)], sum(v for k, v in ct.items() if k[0] == 'SUM links' and k[3])),
    '; coloured', fr_(ct[('SUM links', 4, 'old colourless', False)], sum(v for k, v in ct.items() if k[0] == 'SUM links' and not k[3])))
say('quark triples filling four, UNION: colourless', fr_(ct[('UNION links', 4, 'old colourless', True)], sum(v for k, v in ct.items() if k[0] == 'UNION links' and k[3])),
    '; coloured', fr_(ct[('UNION links', 4, 'old colourless', False)], sum(v for k, v in ct.items() if k[0] == 'UNION links' and not k[3])))
c = Counter()
for idx in qtr:
    T = int(FR[list(idx)].sum())
    c[('old colourless', cl_old(idx), '|T|', abs(T), 'SUM fills four', occ_sum(idx) == 4)] += 1
tab('quark triples: (colourless, |own time T| of the sum, SUM fills four) : count', c,
    key=lambda kv: (kv[0][1], kv[0][3], kv[0][5]))

say('')
say('=== 3d. The 2240 closed triples a + b + c = 0 (all roots) ===')
closed = []
for a, b in itertools.combinations(range(N), 2):
    s = tuple((-(R8[a] + R8[b])).tolist())
    if s in IDX and IDX[s] > b:
        closed.append((a, b, IDX[s]))
say('closed triples:', len(closed), '; SUM frame is zero for all of them (the sum is the zero vector): occupies no link')
tab('closed triples: (links of the three, UNION links) : count',
    Counter((tuple(sorted(int(NL[i]) for i in t)), occ_union(t)) for t in closed))
say('closed triples: old colourless:', sum(cl_old(t) for t in closed), ' no ripple of three:', sum(cl_rip(t) for t in closed))

say('')
say('=== 3e. The same with the tick\'s-frame colour (CRY-1561: no ripple of three in the summed bits) ===')
TQ = [i for i in range(N) if TRIP[i]]
say('tick\'s-frame quark roots (triplets and anti-triplets, without X):', len(TQ),
    dict(Counter(int(NL[i]) for i in TQ)), '(links : count)')
c = Counter()
for idx in itertools.combinations(TQ, 2):
    c[('pairs', 'no ripple of three', cl_rip(idx), 'SUM links', occ_sum(idx))] += 1
    c[('pairs', 'no ripple of three', cl_rip(idx), 'UNION links', occ_union(idx))] += 1
tab('tick\'s-frame quark pairs : count', c)
FQ, RQ = FR[TQ], RIP[TQ]
c = Counter()
n = len(TQ)
for a in range(n):
    for b in range(a + 1, n):
        Fs = FQ[a] + FQ[b] + FQ[b + 1:]
        Rs = RQ[a] + RQ[b] + RQ[b + 1:]
        Un = (FQ[a] != 0) | (FQ[b] != 0) | (FQ[b + 1:] != 0)
        ms, us, cr = (Fs != 0).sum(1), Un.sum(1), ~Rs.any(1)
        for m, u, k in zip(ms.tolist(), us.tolist(), cr.tolist()):
            c[('triples', 'no ripple of three', k, 'SUM links', m)] += 1
            c[('triples', 'no ripple of three', k, 'UNION links', u)] += 1
tab('tick\'s-frame quark triples : count', c)
say('STRUCTURE (CRY-1051): f = <alpha, b> is congruent mod 3 to the tick\'s-frame triality. Check on link 0:')
tri = lambda i: {'3': 1, '3b': 2}.get(TF[i].colour, 0)
say('   roots with f = triality mod 3:', sum(1 for i in range(N) if int(FR[i, 0]) % 3 == tri(i)),
    '; with f = -triality mod 3:', sum(1 for i in range(N) if int(FR[i, 0]) % 3 == (3 - tri(i)) % 3), 'of 240')
say('   so a combination with tick\'s-frame triality not zero always occupies link 0; links 1, 2, 3 are not so protected:')
c = Counter()
for i in range(N):
    c[('triality', tri(i), 'links empty', tuple(np.where(FR[i] == 0)[0].tolist()))] += 1
tab('   single roots: (tick\'s-frame triality, empty links) : count', c)

say('')
say('=== 4. P4: the neutrinos (old labels: nu and -nu, 8 roots, each on three links) ===')
nus = [i for i in range(N) if OLD[i].kind in ('nu', '-nu')]
for i in nus:
    say('  ', OLD[i].kind, 'generation', OLD[i].generation, 'frame', tuple(FR[i]), 'missing link', miss[i], 'T', int(FR[i].sum()),
        '| tick\'s-frame kind', TF[i].kind)
c = Counter(); named = Counter()
for i in nus:
    for j in range(N):
        if j == i:
            continue
        s = tuple((R8[i] + R8[j]).tolist())
        rel = 'sum zero' if not any(s) else 'sum a root' if s in IDX else 'other'
        m = occ_sum((i, j))
        fillsmiss = FR[j, miss[i]] != 0          # does the partner have something on the neutrino's empty link?
        c[('partner links', int(NL[j]), 'SUM links', m)] += 1
        g = OLD[j].generation
        same = 'same generation' if g is not None and abs(g) == abs(OLD[i].generation) else 'other generation' if g is not None else '-'
        sign = '' if g is None else ('same sign' if (g > 0) == (OLD[i].generation > 0) else 'opposite sign')
        named[(OLD[j].kind.lstrip('-') if g is not None else OLD[j].kind, same, sign, rel, 'SUM links', m)] += 1
tab('a neutrino with any other root (8 x 239): (links of the partner, SUM links) : count', c)
tab('a neutrino with a named partner: (partner kind, generation, sign, relation, SUM links) : count over the 8 neutrinos',
    Counter({k: v for k, v in named.items() if k[0] in ('e', 'e^c', 'nu', 'nu^c', 'W_boson', 'Higgs_10_6')}))
say('STRUCTURE: under SUM the pair occupies the neutrino\'s empty link iff the partner does (the neutrino adds 0 there);')
say('  the other three links can cancel. Partners that complete a neutrino to four links, of 239:',
    sorted(Counter(sum(1 for j in range(N) if j != i and occ_sum((i, j)) == 4) for i in nus).items()))
say('  under UNION: partners that occupy the neutrino\'s empty link:',
    sorted(Counter(sum(1 for j in range(N) if j != i and FR[j, miss[i]] != 0) for i in nus).items()))

say('')
say('=== 6. Hostile check ===')
say('(a) the order of the tick: all 256 orders, single roots by links occupied (frame of the turn of four):')
orders = tick.all_orders()
c = Counter()
for o in orders:
    F = frames_for(o)
    c[tuple(sorted(Counter((F != 0).sum(1).tolist()).items()))] += 1
tab('    {links: roots} : number of orders', c)
c = Counter()
for o in orders:
    F = frames_for(o); nl = (F != 0).sum(1)
    c[tuple((k, tuple(sorted({int(nl[i]) for i in range(N) if OLD[i].kind == k}))) for k in ('e', 'e^c', 'nu', 'nu^c'))
      + (('flat quark roots', int(sum(1 for i in Q if nl[i] == 3))),)] += 1
tab('    all 256 orders: links of the leptons (old labels), number of flat quark roots : number of orders', c)
say('(b) a handful of orders, the old-label tables again (old labels do not depend on the order; the frame does):')
sel = [tick.STANDARD_ORDER, tick.LITERAL_ORDER] + [orders[k] for k in (0, 37, 101, 163, 222, 255)]


def summary(F, R=None):
    nl = (F != 0).sum(1)
    flatq = Counter((OLD[i].kind.lstrip('-')) for i in range(N) if nl[i] == 3 and OLD[i].generation is not None)
    lept = {k: sorted({int(nl[i]) for i in range(N) if OLD[i].kind == k}) for k in ('e', 'e^c', 'nu', 'nu^c')}
    p = Counter(); t = Counter()
    for idx in qpairs:
        p[(cl_old(idx), occ_sum(idx, F) == 4)] += 1
    A = np.array(Q)
    FQ_, CQ_ = F[A], COL[A]
    for a in range(len(A)):
        for b in range(a + 1, len(A)):
            Fs = FQ_[a] + FQ_[b] + FQ_[b + 1:]
            Cs = CQ_[a] + CQ_[b] + CQ_[b + 1:]
            ms, cc = (Fs != 0).all(1), ~Cs.any(1)
            t[(True, True)] += int((cc & ms).sum()); t[(True, False)] += int((cc & ~ms).sum())
            t[(False, True)] += int((~cc & ms).sum()); t[(False, False)] += int((~cc & ~ms).sum())
    one = sum(1 for k in QK for g in (1, 2, 3, 4)
              if (F[[i for i in Q if OLD[i].kind == k and abs(OLD[i].generation) == g]].sum(0) != 0).all())
    return dict(links=dict(sorted(Counter(nl.tolist()).items())), flat_matter=dict(sorted(flatq.items())), leptons=lept,
                quark_pairs_colourless_fills=dict(sorted(p.items())), quark_triples_colourless_fills=dict(sorted(t.items())),
                three_colours_one_kind_fill=one)


for o in sel:
    say('   order', o, ':', summary(frames_for(o)))
say('(c) the dictionary: sections 3b, 3c (old labels) against 3e (tick\'s-frame colour read from the bits) above.')
say('(d) the choice of the four links:')
say('    permuting the four links or reversing the turn (C4 inverse) permutes the frame\'s entries: no count changes.')
say('    another four, the latch\'s (alpha, s_1 alpha, s_1 s_2 alpha, s_2 alpha), standard order:')
FL = frames_for(four='latch')
say('   ', summary(FL))
say('    and the powers of the turn of three with the identity doubled is not a four; not tried.')

with open(os.path.join(HERE, 'out.txt'), 'w') as f:
    f.write('\n'.join(OUT) + '\n')
