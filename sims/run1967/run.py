"""Run 1967: why five chi? Sets of k roots with all mutual products +1, k = 1..8: what meets none, the sum, the tick. Exact."""
import sys, os, itertools
sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))); sys.path.insert(0, ROOT)
from collections import Counter
from physics import tick, labels
from physics.e8 import ROOTS, inner, act, neg
TL = {r: labels.tick_frame_label(r) for r in ROOTS}
b = tick.day_vector(); W = tick.tick_matrix()
add = lambda a, c: tuple(x + y for x, y in zip(a, c))
five = sorted([r for r in ROOTS if TL[r].kind == 'e^c'], key=lambda r: TL[r].generation[1])
print('five: mutual', sorted(set(inner(a, c) for a, c in itertools.combinations(five, 2))), ' sum = -b:', tuple(-x for x in b) == tuple(map(int, [sum(v) for v in zip(*five)])))
def report(S, name):
    k = len(S); s = tuple(sum(v) for v in zip(*S))
    perp = [r for r in ROOTS if all(inner(r, c) == 0 for c in S)]
    met = Counter(sum(1 for c in S if inner(r, c) == -1) for r in ROOTS)
    fixed = act(W, s) == s
    kinds = Counter(TL[r].kind for r in perp)
    print(f'{name} k={k}: <sum,sum>={inner(s, s)} (k(k+1)={k*(k+1)}); tick fixes sum: {fixed}; roots meeting none (product 0 with all): {len(perp)} {dict(kinds) if len(perp) <= 20 else ""}')
    print('     roots by how many they meet (product -1):', dict(sorted(met.items())), ' classes by pattern:', len(set(tuple(inner(r, c) for c in S) for r in ROOTS)))
for k in range(1, 6): report(five[:k], 'first of the five')
# extend the five: roots with product +1 with all
ext = [r for r in ROOTS if all(inner(r, c) == 1 for c in five)]
print('sixth candidates:', len(ext), dict(Counter(TL[r].kind for r in ext)))
S = list(five)
while True:
    c = [r for r in ROOTS if all(inner(r, x) == 1 for x in S)]
    if not c: break
    # all choices alike? report number and the kinds
    print(f'   candidates for chi number {len(S)+1}: {len(c)}', dict(Counter(TL[r].kind for r in c)))
    S.append(c[0]); report(S, 'extended')
print('largest set:', len(S))
# how many sets of k mutually +1 roots, and how many have a tick-fixed sum
for k in range(2, 9):
    sets = [(r,) for r in ROOTS]
    for _ in range(k - 1):
        sets = [s + (r,) for s in sets for r in ROOTS if r > s[-1] and all(inner(r, x) == 1 for x in s)]
    nfix = sum(1 for s in sets if act(W, tuple(sum(v) for v in zip(*s))) == tuple(sum(v) for v in zip(*s)))
    ring = sum(1 for s in sets if set(act(W, r) for r in s) == set(s))
    print(f'k={k}: sets {len(sets)}; sum fixed by the tick: {nfix}; set carried into itself by the tick: {ring}')
