"""Run 1965: shapes of chi beyond the ring of five. A shape = a connected graph on k roots: joined roots have product -1 (they meet),
unjoined 0. Its Gram matrix is 2I - A. Which shapes are positive (live in E8), which have a direction of no length (rings: the
wall's kind), which have one negative direction (need E10 and above)? Exact: integers, sympy for inertia. Writes only here."""
import sys, os, itertools
sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))); sys.path.insert(0, ROOT)
from collections import Counter, defaultdict
import numpy as np, sympy as sp
from physics.e8 import ROOTS, inner
LOG = []
def say(*a):
    s = ' '.join(str(x) for x in a); print(s); LOG.append(s); sys.stdout.flush()

def inertia(edges, n):
    G = sp.Matrix(n, n, lambda i, j: 2 if i == j else (-1 if (min(i, j), max(i, j)) in edges else 0))
    p = G.charpoly().as_expr(); x = list(p.free_symbols)[0]
    # count roots by sign exactly (real symmetric: all roots real): Descartes on p(x) and p(-x)
    co = sp.Poly(p, x).all_coeffs()
    def changes(c):
        c = [v for v in c if v != 0]; return sum(1 for a, b in zip(c, c[1:]) if a * b < 0)
    pos = changes(co); neg = changes([v * (-1) ** (len(co) - 1 - i) for i, v in enumerate(co)])
    return pos, n - pos - neg, neg

def canon(n, edges):
    best = None
    for perm in itertools.permutations(range(n)):
        e = tuple(sorted((min(perm[a], perm[b]), max(perm[a], perm[b])) for a, b in edges))
        if best is None or e < best: best = e
    return best

def connected(n, edges):
    adj = defaultdict(set)
    for a, b in edges: adj[a].add(b); adj[b].add(a)
    seen, st = {0}, [0]
    while st:
        v = st.pop()
        for w in adj[v]:
            if w not in seen: seen.add(w); st.append(w)
    return len(seen) == n

say('(1) all connected shapes of k chi (joined = product -1), by the form of 2I - A: (plus, zero, minus) directions')
SHAPES = {}
for n in range(2, 7):
    pairs = list(itertools.combinations(range(n), 2)); seen = set(); tab = Counter()
    for mask in range(1, 1 << len(pairs)):
        edges = [pairs[i] for i in range(len(pairs)) if mask >> i & 1]
        if len(edges) < n - 1 or not connected(n, edges): continue
        degs = tuple(sorted(Counter(v for e in edges for v in e).values()))
        key0 = (len(edges), degs)
        c = canon(n, edges) if n <= 6 else None
        if c in seen: continue
        seen.add(c); i = inertia(set(c), n); tab[(i[1], i[2])] += 1; SHAPES[(n, c)] = i
    say(f'   k = {n}: shapes {len(seen)}: positive (lives in E8) {tab[(0, 0)]}; one direction of no length, none negative {sum(v for (z, m), v in tab.items() if z >= 1 and m == 0)};'
        f' exactly one negative {sum(v for (z, m), v in tab.items() if m == 1)}; two or more negative {sum(v for (z, m), v in tab.items() if m >= 2)}')
say('   the shapes with a direction of no length and none negative (the wall\'s kind), k <= 6:')
for (n, c), i in sorted(SHAPES.items()):
    if i[1] >= 1 and i[2] == 0: say('     k =', n, 'edges', c, 'inertia', i)

def named(n, kind):
    ring = [(i, (i + 1) % n) for i in range(n)]; ring = {(min(a, b), max(a, b)) for a, b in ring}
    if kind == 'ring': return ring
    if kind == 'ring+chord': return ring | {(0, 2)}
    if kind == 'ring+far chord': return ring | {(0, n // 2)}
    if kind == 'all meet': return set(itertools.combinations(range(n), 2))
    if kind == 'wheel': return {(min(a, b) + 1, max(a, b) + 1) for a, b in [(i, (i + 1) % (n - 1)) for i in range(n - 1)]} | {(0, i) for i in range(1, n)}
say('(2) named shapes, k = 3 .. 10: (plus, zero, minus)')
for kind in ('ring', 'ring+chord', 'ring+far chord', 'all meet', 'wheel'):
    say('   ', kind, {n: inertia(named(n, kind), n) for n in range(4 if kind != 'ring' and kind != 'all meet' else 3, 11)})

# (3) in E8: count the sets of roots of each named shape
IP = np.array([[inner(a, b) for b in ROOTS] for a in ROOTS], dtype=np.int8)
def count_embeddings(n, edges, IPm, cap=None):
    """ordered embeddings of the graph (vertex i -> a vector), products -1 on edges, 0 off, distinct vectors."""
    N = IPm.shape[0]; want = [[(-1 if (min(i, j), max(i, j)) in edges else 0) for j in range(n)] for i in range(n)]
    total = 0
    cand0 = range(N)
    def rec(k, chosen, mask):
        nonlocal total
        if k == n: total += 1; return
        idx = np.nonzero(mask)[0]
        for v in idx:
            m2 = mask.copy() if k + 1 < n else None
            if k + 1 < n:
                # constraints for the next vertex against all chosen incl. v are applied lazily
                pass
            ok = True
            chosen.append(v)
            if k + 1 < n:
                m = np.ones(N, dtype=bool)
                for j, c in enumerate(chosen): m &= (IPm[c] == want[k + 1][j])
                rec(k + 1, chosen, m)
            else:
                total += 1
            chosen.pop()
            if cap and total >= cap: return
    m0 = np.ones(N, dtype=bool)
    # fix the first vertex to vector 0 when the vector set is homogeneous: caller multiplies
    rec(0, [], m0)
    return total
def count_e8(n, edges):
    # E8's Weyl group is transitive on roots: fix vertex 0 at root 0 and multiply by 240
    want = [[(-1 if (min(i, j), max(i, j)) in edges else 0) for j in range(n)] for i in range(n)]
    total = 0
    def rec(k, chosen):
        nonlocal total
        m = np.ones(240, dtype=bool)
        for j, c in enumerate(chosen): m &= (IP[c] == want[k][j])
        idx = np.nonzero(m)[0]
        if k == n - 1: total += len(idx); return
        for v in idx: rec(k + 1, chosen + [int(v)])
    rec(1, [0]); return total * 240
def aut(n, edges):
    return sum(1 for p in itertools.permutations(range(n)) if {(min(p[a], p[b]), max(p[a], p[b])) for a, b in edges} == set(edges))
say('(3) in E8: sets of roots forming a ring of k (each meets its two neighbours, product 0 with the rest), and the sum of the ring')
for n in range(3, 10):
    e = named(n, 'ring'); c = count_e8(n, e); a = 2 * n
    say(f'    ring of {n}: {c // a} sets (ordered {c}); form {inertia(e, n)}')
# the sum of every ring is zero?
def ring_sums(n):
    e = named(n, 'ring'); want = [[(-1 if (min(i, j), max(i, j)) in e else 0) for j in range(n)] for i in range(n)]
    out = Counter()
    def rec(k, chosen):
        m = np.ones(240, dtype=bool)
        for j, c in enumerate(chosen): m &= (IP[c] == want[k][j])
        for v in np.nonzero(m)[0]:
            ch = chosen + [int(v)]
            if k == n - 1:
                s = tuple(sum(ROOTS[i][t] for i in ch) for t in range(8)); out[s == (0,) * 8] += 1
            else: rec(k + 1, ch)
    rec(1, [0]); return dict(out)
say('    the sum of a ring is zero (rings through one root): ', {n: ring_sums(n) for n in (3, 4, 5, 6)})
say('    in E8, shapes with a negative direction: ring of 4 + chord', count_e8(4, named(4, 'ring+chord')), ' ring of 5 + chord', count_e8(5, named(5, 'ring+chord')),
    ' four that all meet', count_e8(4, named(4, 'all meet')), ' wheel of 5', count_e8(5, named(5, 'wheel')))

# (4) above the wall: roots of E10 = E8 + U with small coordinates. vector (alpha, a, b), norm = <alpha,alpha> - 2ab
def e8_vectors(norm):
    # vectors of the root lattice of given norm as sums of two roots (norm 4) ; norm 0 -> zero
    if norm == 2: return [tuple(r) for r in ROOTS]
    if norm == 0: return [(0,) * 8]
    if norm == 4:
        s = set()
        for i, a in enumerate(ROOTS):
            for j in np.nonzero(IP[i] == 0)[0]:
                s.add(tuple(x + y for x, y in zip(a, ROOTS[j])))
        return sorted(s)
V = []
R = 2
for a in range(-R, R + 1):
    for b in range(-R, R + 1):
        nrm = 2 + 2 * a * b
        if nrm in (0, 2, 4):
            for al in e8_vectors(nrm): V.append((al, a, b))
say('(4) roots of E10 (E8 + the plane U) with |a|, |b| <=', R, ':', len(V), ' (E8 vectors of norm 4:', len(e8_vectors(4)), ')')
from physics.e8 import CARTAN
A = np.array([v[0] for v in V], dtype=np.int64); ab = np.array([(v[1], v[2]) for v in V], dtype=np.int64)
GA = (A @ CARTAN @ A.T) - np.outer(ab[:, 0], ab[:, 1]) - np.outer(ab[:, 1], ab[:, 0])
assert all(GA[i, i] == 2 for i in range(len(V)))
GA = GA.astype(np.int8)
def exists(n, edges, G, start):
    want = [[(-1 if (min(i, j), max(i, j)) in edges else 0) for j in range(n)] for i in range(n)]
    N = G.shape[0]
    def rec(k, chosen):
        m = np.ones(N, dtype=bool)
        for j, c in enumerate(chosen): m &= (G[c] == want[k][j])
        idx = np.nonzero(m)[0]
        if len(idx) == 0: return None
        if k == n - 1: return chosen + [int(idx[0])]
        for v in idx[:400]:
            r = rec(k + 1, chosen + [int(v)])
            if r: return r
        return None
    for s in start:
        r = rec(1, [s])
        if r: return r
    return None
i0 = [i for i, v in enumerate(V) if v[1] == 0 and v[2] == 0][:1] + [i for i, v in enumerate(V) if v[1] != 0 or v[2] != 0][:40]
for name, n in (('ring+chord', 4), ('all meet', 4), ('ring+chord', 5), ('ring+far chord', 6), ('wheel', 5), ('all meet', 5), ('wheel', 6), ('ring+chord', 6), ('ring+chord', 7), ('all meet', 6)):
    e = named(n, name); r = exists(n, e, GA, i0)
    say(f'    {name} of {n}: form {inertia(e, n)}: in E10 (this window):', 'YES ' + str([(V[i][1], V[i][2]) for i in r]) if r else 'not found')
# rings on the stack: the sum of a ring is a multiple of delta
open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'out.txt'), 'w').write('\n'.join(LOG) + '\n')
