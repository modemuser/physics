"""Run 1787 part D, small: what u (the common direction of the four copies) measures on the members (exact)."""
import sys
sys.path.insert(0, '<local-path>')
from fractions import Fraction as Fr
from collections import defaultdict
from base import *
from common import C8
def ip(v, w): return sum(Fr(v[i])*C8[i][j]*Fr(w[j]) for i in range(8) for j in range(8) if C8[i][j])
u = (0, Fr(1, 2), 0, 0, Fr(-1, 2), 0, 0, 0)
d = defaultdict(set)
for v in Mp: d[name(v)].add(ip(u, v))
print("<u, member> by name:", {k: sorted(s) for k, s in d.items()})
print("<u, Higgs-shaped>:", sorted(set((Fr(Q3(v), 3), Fr(T2(v), 2), ip(u, v)) for v in Hset)))
print("<u, root> by kind:", {k: sorted(set(ip(u, v) for v in roots if kind(v) == k)) for k in ('gluon', 'W_L', 'leptoquark', 'triplet', 'carrier', 'colourless-other')})
