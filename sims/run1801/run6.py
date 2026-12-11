"""Run 1801 part 6: Hurwitz sub-orders (quaternion sub-orders, D4) of one structure."""
import sys, pickle, io, contextlib, json
sys.path.insert(0, '<local-path>')
with contextlib.redirect_stdout(io.StringIO()):
    import run as P1
from run import *
import numpy as np
from collections import Counter
D = pickle.load(open('<local-path>', 'rb'))
r0 = D['r0']; T = D['tables'][0].astype(np.int64)
imag = [i for i in range(N) if G[i, r0] == 0]
subs = set()
for e1 in imag:
    for e2 in imag:
        if G[e1, e2] != 0: continue
        e12 = int(T[e1, e2]); basis = [r0, e1, e2, e12]
        sp = frozenset(i for i in range(N) if all(True for _ in [0]) and sum(G[i, b] ** 2 for b in basis) == 8)  # |x|^2=1 => sum <x,f>^2 = 2*... see below
        subs.add(sp)
print(Counter(len(s) for s in subs), len(subs))
# check: unit x in span of orthonormal f-hat: sum (<x,f>/2)^2... with <x,f> = G: coordinates G/2 normalised: sum (G/2)^2 = 1 -> sum G^2 = 4*... recompute
subs2 = set()
for e1 in imag:
    for e2 in imag:
        if G[e1, e2] != 0: continue
        basis = [r0, e1, e2, int(T[e1, e2])]
        subs2.add(frozenset(i for i in range(N) if sum(int(G[i, b]) ** 2 for b in basis) == 4))
print("Hurwitz sub-orders (D4 closed under the product) through the identity in one structure:", len(subs2), Counter(len(s) for s in subs2))
Vs = [s for s in subs2]
# closedness
ok = all(all(int(T[a, b]) in s for a in s for b in s) for s in subs2)
print("each closed under the product:", ok)
json.dump(dict(hurwitz_suborders=len(subs2)), open('<local-path>', 'w'))
