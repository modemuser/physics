"""shared set-up for run 1380 (imports the calculator tower/; exact)."""
import sys, itertools, json
from fractions import Fraction as F
from collections import Counter, defaultdict
sys.path.insert(0, '.')
from tower import e8, standard_model as sm, days, sixteen
R = e8.ROOTS; N = 240; IDX = e8.INDEX; P = e8.pair
M = sm.build(); ROWS = M['rows']; COPY = M['COPY']; LAB = sm.LAB
member = M['member']
def perm_of_fn(f): return [IDX[tuple(int(x) for x in f(v))] for v in R]
def word_fn(word):
    def f(v):
        for j in word: v = e8.mirror_node(j, v)
        return v
    return f
def compose(p, q): return [p[q[i]] for i in range(N)]       # first q then p
def power(p, k):
    out = list(range(N))
    for _ in range(k): out = [p[x] for x in out]
    return out
def cycles(p):
    seen = [False]*len(p); out = []
    for i in range(len(p)):
        if not seen[i]:
            c = [i]; seen[i] = True; j = p[i]
            while j != i: c.append(j); seen[j] = True; j = p[j]
            out.append(c)
    return out
def order_of(p):
    q = list(p); k = 1; ident = list(range(N))
    while q != ident: q = [p[x] for x in q]; k += 1
    return k
IDENT = list(range(N))
def copy_roots(t): return [i for i, v in enumerate(R) if COPY.get(v) == t]
COPIES = {t: copy_roots(t) for t in LAB}
def weak2(i): return P(R[i], e8.node(1))
def is_W(i): return weak2(i) != 0
