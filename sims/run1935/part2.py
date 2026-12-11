# Run 1935 part 2: ring-5 phase vs generation index; which white triples are roots; mean-velocity reading.
import numpy as np, os, sys, cmath, math
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..'))
from collections import Counter, defaultdict
from physics import e8, tick, labels
W = np.array(tick.tick_matrix()); TH = tuple(int(x) for x in tick.THETA)
ROOTS = [tuple(r) for r in e8.ROOTS]; RS = set(ROOTS)
B = {r: tuple(tick.bits(r)) for r in ROOTS}; TF = {r: labels.tick_frame_label(r) for r in ROOTS}
OUT = []
def P(*a):
    s = ' '.join(str(x) for x in a); OUT.append(s); print(s)
def f5(g, k): return sum(g[t] * cmath.exp(-2j * math.pi * k * t / 5) for t in range(30))
# (a) c51 (turns) vs gen index a for single-index kinds: find m,kappa with c51 = kappa + m a/5
for k in ('Q', 'Qbar', 'u^c', 'ubar(u)', 'e^c', 'ebar'):
    rs = [r for r in ROOTS if TF[r].kind == k]
    pts = sorted({(TF[r].generation[1], round(((cmath.phase(f5(B[r], 1)) / (2 * math.pi)) * 5) % 5, 6)) for r in rs})
    P(k, 'generation index a -> 5*c51 mod 5:', pts)
# two-index kinds: pair (a,b) and amplitude type
for k in ('L', 'd^c', 'nu^c/singlet'):
    rs = [r for r in ROOTS if TF[r].kind == k]
    d = defaultdict(set)
    for r in rs:
        g = TF[r].generation
        key = g[1] if g[0] == '2' else g[1:]
        pair = g[1]
        if g[0] == '2': diff = (pair[1] - pair[0]) % 5; d[min(diff, 5 - diff)].add(round(abs(f5(B[r], 1)) / 15, 4))
        else: d[('r', (g[2] - g[1]) % 5)].add(round(abs(f5(B[r], 1)) / 15, 4))
    P(k, 'pair label: cyclic distance of the pair (or r (to-from)) -> |a_51| values', {str(a): sorted(b) for a, b in d.items()})
# (b) the 1000 triples on the ring through +theta (kind Qbar in the tick's-frame labels) and on the ring through -theta (Q)
def orbit(r):
    o = [r]; v = tuple(int(x) for x in W @ np.array(r))
    while v != r: o.append(v); v = tuple(int(x) for x in W @ np.array(v))
    return o
for name, ring in (('ring through +theta', orbit(TH)), ('ring through -theta', orbit(tuple(-x for x in TH)))):
    P('--', name, 'kind', TF[ring[0]].kind)
    cnt = Counter(); kinds = Counter(); mean = Counter()
    for a in range(30):
        for b in range(a + 1, 30):
            for c in range(b + 1, 30):
                if len({a % 3, b % 3, c % 3}) < 3: continue
                s = tuple(B[ring[a]][t] + B[ring[b]][t] + B[ring[c]][t] for t in range(30))
                v = tuple(np.array(ring[a]) + np.array(ring[b]) + np.array(ring[c]))
                pat = (len({a % 2, b % 2, c % 2}), len({a % 5, b % 5, c % 5}))
                cnt[(pat, v in RS)] += 1
                if v in RS: kinds[TF[v].kind] += 1
                mean[max(abs(x) for x in s)] += 1
    P('pattern (distinct isospin residues, distinct generation residues), sum is root:', dict(sorted(cnt.items())))
    P('kinds of the sums that are roots', dict(kinds), '| max|sum| distribution', dict(sorted(mean.items())))
    # same isospin AND same generation: places differ by multiples of 10 only
    # sum/3 as a velocity:
    P('triples with max|sum|/3 > 1 :', mean[4], ' = those with places a, a+10, a+20:', sum(1 for a in range(10)))
with open(os.path.join(HERE, 'out2.txt'), 'w') as f: f.write('\n'.join(OUT) + '\n')
