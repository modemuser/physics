"""Run 1972: colour and the frame. Exact. src/python/physics/ read-only. Older labels (colour on nodes 1 and 3), the same in which the turn of four is taken."""
import sys; sys.dont_write_bytecode = True
import itertools
import physics.frame as F, physics.labels as Lb
from collections import Counter, defaultdict
R = list(F.ROOTS); IDX = {r: i for i, r in enumerate(R)}
fr = [tuple(F.frame(r)) for r in R]; old = [Lb.old_label(r) for r in R]
inner = F.inner
T = lambda f: sum(f); m2 = lambda f: sum(f) ** 2 - sum(x * x for x in f)
add = lambda *fs: tuple(sum(x) for x in zip(*fs))
neg = lambda r: tuple(-x for x in r)
# the colour roots: the six roots in the span of alpha_1, alpha_3 (nodes 1 and 3 of the diagram)
e = lambda k: tuple(int(i == k - 1) for i in range(8))
a1, a3 = e(1), e(3); a13 = tuple(x + y for x, y in zip(a1, a3))
GL = [a1, a3, a13, neg(a1), neg(a3), neg(a13)]
assert all(g in IDX for g in GL)
print('the six colour roots (older labels): frames', [(fr[IDX[g]], old[IDX[g]].kind) for g in GL])
refl = lambda g, r: tuple(x - inner(r, g) * y for x, y in zip(r, g))
# P1
bad = 0
for r in R:
    for g in GL[:3]:
        s = refl(g, r); k = inner(r, g) * F.day_sum(g)
        if fr[IDX[s]] != tuple(x - k for x in fr[IDX[r]]): bad += 1
print('P1: v(s_g a) = v(a) - <a,g> f(g) w  fails on', bad, 'of', 240 * 3, '(root, colour reflection) pairs;  f of the colour roots:', [F.day_sum(g) for g in GL[:3]])
# colour weight of a vector: its products with alpha_1, alpha_3
cw = lambda v: (inner(v, a1), inner(v, a3))
# the quark kinds, by (kind, generation): three colours each
groups = defaultdict(list)
for i, l in enumerate(old):
    if str(l.colour) not in ('1', 'None', '8') and l.kind.lstrip('-') in ('u', 'd', 'u^c', 'd^c'): groups[(l.kind, str(l.generation))].append(i)
print('quark (kind, generation) groups:', len(groups), ' sizes', Counter(len(v) for v in groups.values()))
tab = Counter()
for (k, g), ms in sorted(groups.items()):
    ms = sorted(ms, key=lambda i: T(fr[i]))
    Ts = tuple(T(fr[i]) for i in ms); M = tuple(m2(fr[i]) for i in ms)
    spat = {tuple(4 * x - T(fr[i]) for x in fr[i]) for i in ms}       # four times the spatial part: f_i - T/4
    tab[(k, Ts, M, len(spat))] += 1
print('P1/P3: per quark kind: (kind, own times of the three colours, their m^2, number of distinct spatial parts) x generations')
for k, v in sorted(tab.items()): print('   ', k, 'x', v)
print('P3: groups with exactly one colour at |T| = 2:', sum(1 for ms in groups.values() if sum(abs(T(fr[i])) == 2 for i in ms) == 1), 'of', len(groups))
# P2: a set's summed frame is colour-blind iff the set is colourless. Test on all single roots, pairs and a sample of triples.
import random; random.seed(1)
def blind(S):
    v0 = add(*[fr[i] for i in S])
    return all(add(*[fr[IDX[refl(g, R[i])]] for i in S]) == v0 for g in GL[:3])
def colourless(S):
    v = tuple(sum(R[i][k] for i in S) for k in range(8)); return cw(v) == (0, 0)
c = Counter()
for i in range(240): c[('1', colourless([i]), blind([i]))] += 1
for S in itertools.combinations(range(240), 2): c[('2', colourless(S), blind(S))] += 1
for _ in range(200000):
    S = random.sample(range(240), 3); c[('3', colourless(S), blind(S))] += 1
print('P2: (size, colourless, frame colour-blind) counts:', sorted(c.items()))
# P4: three quarks, one of each colour. Left-handed quarks u, d of one generation and the right-handed ones (-u^c, -d^c).
def colour_of(i): return str(old[i].colour)
quarks = [i for i, l in enumerate(old) if l.kind in ('u', 'd', '-u^c', '-d^c')]
anti = [i for i, l in enumerate(old) if l.kind in ('-u', '-d', 'u^c', 'd^c')]
print('quark roots', len(quarks), Counter(old[i].kind for i in quarks), ' colours', Counter(colour_of(i) for i in quarks))
res = defaultdict(Counter); ex = {}
for S in itertools.combinations(quarks, 3):
    if not colourless(S): continue
    gens = {str(old[i].generation) for i in S}
    content = tuple(sorted(old[i].kind for i in S)); v = add(*[fr[i] for i in S]); mm = m2(v)
    key = (content, 'one generation' if len(gens) == 1 else 'mixed generations')
    res[key][('time-like' if mm > 0 else 'space-like' if mm < 0 else 'null/zero')] += 1
    ex.setdefault((key, mm > 0), (v, T(v), mm))
print('P4: colourless threes of quarks, by content: counts time-like / space-like, and one example (frame, T, m^2)')
tot = Counter()
for key in sorted(res):
    print('   ', key, dict(res[key]), ' e.g.', {k[1]: v for k, v in ex.items() if k[0] == key})
    tot.update(res[key])
print('   all colourless threes:', dict(tot))
# same quark, three colours
same = Counter()
for (k, g), ms in groups.items():
    v = add(*[fr[i] for i in ms]); mid = sorted(ms, key=lambda i: T(fr[i]))[1]
    same[(k, v == tuple(3 * x for x in fr[mid]), 'time-like' if m2(v) > 0 else 'space-like')] += 1
print('P4: the three colours of one quark add to three times the middle colour:', sorted(same.items()))
# P5: quark with antiquark, colourless
res2 = Counter(); m2s = Counter()
for i in quarks:
    for j in anti:
        if colourless((i, j)) and R[j] != neg(R[i]):
            v = add(fr[i], fr[j]); mm = m2(v); res2['time-like' if mm > 0 else 'space-like' if mm < 0 else ('zero' if not any(v) else 'null')] += 1; m2s[mm] += 1
print('P5: colourless quark-antiquark pairs (not a root and its opposite):', dict(res2), ' m^2 values', sorted(m2s.items()))
# P6: m^2 of a lone quark by colour, and what is colour-blind
print('P6: for a lone quark the spatial part (f_i - T/4) is the same for its three colours in', sum(v for k, v in tab.items() if k[3] == 1), 'of', sum(tab.values()), 'groups; its m^2 takes the three values listed above.')
# gluon frames as differences: v(colour c') - v(colour c) is a multiple of w
print('   a colour step moves the frame by', sorted({tuple(x - y for x, y in zip(fr[b], fr[a])) for ms in groups.values() for a in ms for b in ms if a != b}))
