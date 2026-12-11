import sys, os, json, itertools
sys.dont_write_bytecode = True
sys.path.insert(0, '<local-path>')
import numpy as np
from collections import Counter, defaultdict
from physics import tick
from physics.e8 import THETA, I8, ROOTS
orders = tick.all_orders()
edges = [(0, 8), (8, 7), (7, 6), (6, 5), (5, 4), (4, 3), (4, 2), (3, 1)]
def orient(o):
    pos = {n: i for i, n in enumerate(o)}
    return tuple(int(pos[u] < pos[v]) for u, v in edges)
def ring_of(W, r):
    c = [tuple(r)]; y = tuple(r)
    while True:
        y = tuple(int(v) for v in W @ np.array(y))
        if y == c[0]: break
        c.append(y)
    return c
TH = np.array(THETA)
mem = {}
for o in orders:
    W = tick.tick_matrix(o); rp = set(ring_of(W, THETA)); ori = orient(o)
    mem[ori] = {k: ('+' if tuple(int(v) for v in I8[k-1]) in rp else '-' if tuple(-int(v) for v in I8[k-1]) in rp else '') for k in range(1, 9)}
uni = Counter(tuple(k for k in range(1, 9) if mem[o][k]) for o in mem)
print('union distribution', sorted(uni.items(), key=lambda x: (len(x[0]), x[0])))
print('number of nodes on the rings:', sorted(Counter(len(k) for k in uni.elements()).items()))
# which edge bits decide membership of node k
for k in range(1, 9):
    for r in range(0, 4):
        found = None
        for sub in itertools.combinations(range(8), r):
            d = defaultdict(set)
            for ori in mem: d[tuple(ori[i] for i in sub)].add(mem[ori][k] != '')
            if all(len(v) == 1 for v in d.values()):
                found = sub; break
        if found is not None: print('node', k, 'on the rings decided by edges', [edges[i] for i in found]); break
    else: print('node', k, 'needs more than 3 edges')
# pairs of orders with the same partition: relation
G = {}
for o in orders:
    pass
import json
res = json.load(open('<local-path>'))
E8 = {}
R = np.array(ROOTS)
from physics.e8 import CARTAN
THROW = TH @ CARTAN
def part(o):
    W = tick.tick_matrix(o); P = np.eye(8, dtype=np.int64); Gm = []
    for t in range(30): Gm.append(R @ P.T @ THROW); P = W @ P
    Gm = np.array(Gm).T; E = (Gm == 0).sum(1)
    d = defaultdict(list)
    for i, e in enumerate(E.tolist()): d[e].append(i)
    return frozenset(frozenset(v) for v in d.values())
grp = defaultdict(list)
for o in orders: grp[part(o)].append(orient(o))
pairs = [v for v in grp.values()]
print('xor of the two orientations in a pair:', Counter(tuple(a ^ b for a, b in zip(*v)) for v in pairs))
print('--- rule check')
bad = 0
for ori in mem:
    for k, (ea, eb) in {8: (0, 1), 7: (1, 2), 6: (2, 3), 5: (3, 4)}.items():
        # edge (u,v) bit 1 = u before v. Node k pass-through iff the two edges point one in, one out.
        # edge ea=(x,k) type or (k,x): compute in/out at k
        def outd(e):
            u, v = edges[e]; b = ori[e]
            return b if u == k else 1 - b   # 1: k first (out), 0: k later (in)
        ptc = outd(ea) != outd(eb)
        if ptc != bool(mem[ori][k]): bad += 1
print('nodes 5..8 on the rings iff passing through (one edge in, one out): mismatches', bad)
tab = Counter()
for ori in mem:
    outs = tuple(((ori[e] if edges[e][0] == 4 else 1 - ori[e])) for e in (4, 5, 6))
    tab[(outs, bool(mem[ori][4]))] += 1
print('node 4: (out-bits to 5,3,2 ; on rings):', sorted(tab.items()))
