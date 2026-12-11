import sys, os, itertools, json
sys.dont_write_bytecode = True
sys.path.insert(0, '<local-path>')
import numpy as np
from collections import Counter, defaultdict
from physics import e8, tick
from physics.e8 import ROOTS, THETA, S, CARTAN, I8, INDEX, word
HERE = os.path.dirname(os.path.abspath(__file__))
orders = tick.all_orders()
R = np.array(ROOTS, dtype=np.int64)               # 240 x 8
TH = np.array(THETA); THROW = TH @ CARTAN
def mpow(M, n):
    X = I8.copy()
    for _ in range(n): X = M @ X
    return X
# polynomial p = Phi1 Phi2 Phi3 Phi5 as integer matrix poly
def polymat(W):
    # (W-1)(W+1)(W^2+W+1)(W^4+W^3+W^2+W+1)
    A = (W - I8) @ (W + I8) @ (W @ W + W + I8) @ (W@W@W@W + W@W@W + W@W + W + I8)
    return A
import sympy
x = sympy.symbols('x')
target = sympy.Poly((x-1)*(x+1)*(x**2+x+1)*(x**4+x**3+x**2+x+1), x)
edges = [(0, 8), (8, 7), (7, 6), (6, 5), (5, 4), (4, 3), (4, 2), (3, 1)]
def orient(o):
    pos = {n: i for i, n in enumerate(o)}
    return tuple(int(pos[u] < pos[v]) for u, v in edges)
def bitsmat(W):
    P = I8.copy(); G = []
    for t in range(30):
        G.append(R @ P.T @ THROW)   # g_t(alpha) = THROW . (P alpha)
        P = W @ P
    return np.array(G).T            # 240 x 30
res = {}
parts = {}
for o in orders:
    W = tick.tick_matrix(o)
    d = {}
    d['order30'] = bool((mpow(W, 30) == I8).all())
    d['polyW0'] = bool((polymat(W) == 0).all())
    cp = sympy.Poly(sympy.Matrix(W.tolist()).charpoly(x).as_expr(), x)
    d['charpoly'] = (cp == target)
    # rings
    seen = set(); ringl = Counter()
    for r in ROOTS:
        if r in seen: continue
        c = [r]; y = r
        while True:
            y = tuple(int(v) for v in W @ np.array(y))
            if y == r: break
            c.append(y)
        seen.update(c); ringl[len(c)] += len(c)
    d['rings'] = dict(sorted(ringl.items()))
    G = bitsmat(W)
    E = (G == 0).sum(1); Q = 30 - E
    cls = list(zip(E.tolist(), Q.tolist()))
    d['classes'] = sorted(Counter(cls).items())
    b = np.array(tick.day_vector(o)); d['b'] = tuple(b.tolist()); d['bb'] = int(b @ CARTAN @ b)
    f = R @ CARTAN @ b
    d['fhist'] = sorted(Counter(f.tolist()).items())
    # class vs |f|
    m = defaultdict(set)
    for fi, c in zip(f.tolist(), cls): m[abs(fi)].add(c)
    d['class_by_absf'] = {k: sorted(v) for k, v in sorted(m.items())}
    d['absf_consistent'] = all(len(v) == 1 for k, v in m.items() if k != 0)
    d['f0_split'] = sorted(Counter(c for fi, c in zip(f.tolist(), cls) if fi == 0).items())
    # harmonics: g_t sum identity -> polynomial annihilates sequence
    d['sizes'] = sorted(Counter(np.abs(G).max(1).tolist()).items())
    d['bit_values'] = sorted(set(G.flatten().tolist()))
    # straight movers
    d['straight'] = int((np.abs(f) == Q).sum())
    d['straight_roots_Q>0'] = int(((np.abs(f) == Q) & (Q > 0)).sum())
    # size-two bit roots
    two = np.where((np.abs(G) == 2).any(1))[0]
    d['n_two'] = len(two)
    d['n_two_ticks'] = sorted(Counter((np.abs(G[two]) == 2).sum(1).tolist()).items())
    # rings through theta and -theta
    def ring_of(r):
        c = [r]; y = r
        while True:
            y = tuple(int(v) for v in W @ np.array(y))
            if y == r: break
            c.append(y)
        return c
    rt = ring_of(tuple(THETA)); rm = ring_of(tuple(-TH))
    d['ring_theta_len'] = len(rt)
    ringset = set(rt) | set(rm)
    d['two_are_rings'] = (ringset == {ROOTS[i] for i in two})
    simple = []
    for k in range(1, 9):
        a = tuple(int(v) for v in I8[k-1])
        if a in ringset: simple.append(k)
        # negative simple root too
    d['simple_on_rings'] = simple
    d['ring_theta_f'] = sorted(set(int(inner) for inner in (np.array(rt) @ CARTAN @ b)))
    res[o] = d
    parts[o] = tuple(sorted(tuple(sorted(np.where((E == e) & (Q == q))[0].tolist())) for e, q in set(cls)))
    d['orient'] = orient(o)
# summaries
out = {}
def allsame(key):
    c = Counter(json.dumps(res[o][key], default=str) for o in orders)
    return c
for k in ['order30', 'polyW0', 'charpoly', 'rings', 'classes', 'bb', 'fhist', 'class_by_absf', 'absf_consistent', 'f0_split', 'sizes', 'bit_values', 'straight', 'straight_roots_Q>0', 'n_two', 'n_two_ticks', 'ring_theta_len', 'two_are_rings', 'simple_on_rings', 'ring_theta_f']:
    c = allsame(k)
    out[k] = {kk: v for kk, v in c.items()}
    print(k, len(c), 'distinct;', [(kk[:150], v) for kk, v in c.most_common(6)])
print('distinct partitions', len(set(parts.values())))
pc = Counter(parts.values()); print(sorted(pc.values()))
# flip graph
def flip(o):   # first factor to the end
    return tuple(o[1:]) + (o[0],)
def flip_last(o):
    return (o[-1],) + tuple(o[:-1])
def canon(o):  # orders are only equal as orientation; map to the canonical order in the list
    ori = orient(o)
    for q in orders:
        if orient(q) == ori: return q
    raise
# note all_orders keeps one linear extension per orientation; use orientation as key
byori = {orient(o): o for o in orders}
def nodeflip(ori, k):
    # flip the orientation of edges at k (only valid if k is source or sink)
    o = byori[ori]
    pos = {n: i for i, n in enumerate(o)}
    nb = [(i, e) for i, e in enumerate(edges) if k in e]
    return None
# build flips via sink/source: use order, move first factor to end, orientation of edges at that node reverse
adj = defaultdict(list)
for o in orders:
    o2 = flip(o); k = o[0]
    adj[orient(o)].append((orient(o2), k)); 
    adj[orient(o2)].append((orient(o), k))
def comps(excl):
    seen = {}; n = 0
    for s in byori:
        if s in seen: continue
        stack = [s]; seen[s] = n
        while stack:
            u = stack.pop()
            for v, k in adj[u]:
                if k in excl: continue
                if v not in seen: seen[v] = n; stack.append(v)
        n += 1
    return n, seen
print('flip components, all nodes allowed:', comps(set())[0])
n, comp = comps({8})
print('flip components, node 8 flips forbidden:', n)
cc = Counter(comp.values()); print(sorted(cc.values()))
# do the partitions of orders in one component relate by an element fixing theta up to sign? check: partition class sizes per component
cpart = defaultdict(set)
for o in orders: cpart[comp[orient(o)]].add(parts[o])
print('distinct partitions per component', {k: len(v) for k, v in cpart.items()})
# patterns of edges (0,8),(8,7),(4,2),(4,5 ->(5,4)) ...
def pat(o, a, b):
    pos = {n: i for i, n in enumerate(o)}; return int(pos[a] < pos[b])
print('component vs (s0 before s8, s8 before s7):')
tab = defaultdict(Counter)
for o in orders: tab[(pat(o,0,8), pat(o,8,7))][comp[orient(o)]] += 1
print(dict(tab))
# facts by pattern
def sig(o): return json.dumps([res[o][k] for k in ['simple_on_rings','straight','ring_theta_f']], default=str)
tab2 = defaultdict(Counter)
for o in orders: tab2[(pat(o,0,8), pat(o,8,7))][sig(o)] += 1
for k, v in tab2.items(): print('pattern (0<8, 8<7)', k, dict(v))
tab3 = defaultdict(Counter)
for o in orders: tab3[(pat(o,0,8), pat(o,8,7), pat(o,2,4), pat(o,5,4))][sig(o)] += 1
print('finer: 0<8, 8<7, 2<4, 5<4', {k: len(v) for k, v in tab3.items()})
# partitions as images under W(E7)xZ2: test that two partitions are related by an element fixing +-theta
# invariant: for each partition, class of theta-orthogonal roots structure: count per class of roots at each <alpha,theta> in {-2,-1,0,1,2}
def inv(o):
    G = R @ CARTAN @ TH
    W = tick.tick_matrix(o)
    Gm = bitsmat(W); E = (Gm==0).sum(1)
    d = Counter(zip(G.tolist(), E.tolist(), (30-E).tolist()))
    return tuple(sorted(d.items()))
ic = Counter(inv(o) for o in orders); print('distinct (<a,theta>,class) multisets', len(ic), sorted(ic.values()))
# the 8-pattern: per order, classes' multisets of the 56+...: also theta's own class/ring
th = {o: counts for o in orders for counts in [tick.counts(tuple(THETA), o)]}
print('class of theta over orders', Counter(th.values()))
json.dump({str(o): {k: v for k, v in res[o].items()} for o in orders}, open(os.path.join(HERE, 'results.json'), 'w'), default=str)
