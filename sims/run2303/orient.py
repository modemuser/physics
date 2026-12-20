import math, itertools, collections, numpy as np
from physics import observer as OB
from physics.spacetime import cartan
for n in (10, 12):
    C = cartan(n); edges = [(i, j) for i in range(n) for j in range(i + 1, n) if C[i][j]]
    ys = []
    for bits in itertools.product((0, 1), repeat=len(edges)):
        succ = collections.defaultdict(list); indeg = [0] * n
        for (i, j), b in zip(edges, bits):
            a, c = (i, j) if b else (j, i); succ[a].append(c); indeg[c] += 1
        order, q = [], [v for v in range(n) if indeg[v] == 0]
        while q:
            v = q.pop(); order.append(v)
            for c in succ[v]:
                indeg[c] -= 1
                if indeg[c] == 0: q.append(c)
        ys.append(round(OB.structural_observer(n, 0, tuple(order)).y, 9))
    cnt = collections.Counter(ys); lam = OB.stretch(n)
    print(f'E{n}: {len(edges)} edges, {len(ys)} orientations, {len(cnt)} distinct y0; range {min(ys):+.6f} .. {max(ys):+.6f}; ln lambda = {math.log(lam):.6f}')
    print('   most common y0 (value: count):', ', '.join(f'{y:+.5f}: {c}' for y, c in cnt.most_common(12)))
    print('   max |y0| / ln lambda =', max(abs(y) for y in ys) / math.log(lam))
