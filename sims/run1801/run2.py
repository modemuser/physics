"""Run 1801 part 2: tau-compatible products, count, orbits, identity labels, family cycle, cosets. Run after run.py."""
import sys, pickle, json
sys.path.insert(0, '<local-path>')
import io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    import run as P1
from run import *
from tower import charges
import numpy as np
from fractions import Fraction as Fr
from collections import Counter
D = pickle.load(open('<local-path>', 'rb'))
r0ref = D['r0']; TABS = [t.astype(np.int64) for t in D['tables']]; FRAMES = D['frames']
res = {}
def say(*a): print(*a, flush=True)
say("N(r0ref) =", len(TABS), " identity check:", all((T[r0ref] == np.arange(N)).all() and (T[:, r0ref] == np.arange(N)).all() for T in TABS))
# nonassociative / alternative checks on a sample
def assoc(T, a, b, c): return T[T[a, b], c] == T[a, T[b, c]]
T0 = TABS[0]
nonassoc = sum(1 for a in range(0, N, 7) for b in range(0, N, 11) for c in range(0, N, 13) if not assoc(T0, a, b, c))
alt = all(T0[T0[a, a], b] == T0[a, T0[a, b]] for a in range(N) for b in range(0, N, 5))
say("non-associative triples in a sample:", nonassoc, " left alternative on sample:", alt)

# ---- W(E8) transport: perm taking r0ref to every root
BFS = {r0ref: np.arange(N)}
queue = [r0ref]
while queue:
    x = queue.pop(0)
    for k in range(8):
        y = int(SIMPLE[k][x])
        if y not in BFS:
            BFS[y] = SIMPLE[k][BFS[x]]; queue.append(y)      # perm: first BFS[x], then s_k
assert len(BFS) == N
def transport(T, pi):
    Tn = np.empty_like(T); Tn[np.ix_(pi, pi)] = pi[T]; return Tn
# all structures with identity r (r in V): compatible ones
compat = []      # (identity r, table)
for r in inV:
    pi = BFS[r]
    assert pi[r0ref] == r
    for T in TABS:
        Tn = transport(T, pi)
        sub = Tn[np.ix_(inV, inV)]
        if all(int(x) in Vset for x in sub.ravel()):
            compat.append((r, Tn))
say("tau-compatible (V closed, identity in V):", len(compat), " per identity:", Counter(r for r, _ in compat).most_common(3), " identities:", len(set(r for r, _ in compat)))
res['N_per_identity'] = len(TABS); res['N_total'] = N * len(TABS)
res['compatible_total'] = len(compat); res['compatible_per_identity'] = Counter(r for r, _ in compat)[inV[0]]
# also: does closing V need identity in V? (any structure whose identity is outside V has V not a subalgebra)
outside = 0
for r in range(N):
    if r in Vset: continue
    pi = BFS[r]
    for T in TABS[:3]:
        Tn = transport(T, pi)
        if all(int(x) in Vset for x in Tn[np.ix_(inV, inV)].ravel()): outside += 1
say("structures with identity outside V and V closed (3 samples per identity):", outside)

# ---- stabiliser group W(D4 perp) of tau_1..tau_4: reflections in roots orthogonal to V
perp = [i for i in range(N) if all(ip8(R[i], tau[j]) == 0 for j in tau)]
say("roots orthogonal to span(tau):", len(perp))
def refl_root_perm(i):
    return np.array([IDX[tuple(int(x) for x in e8.mirror_root(R[i], R[a]))] for a in range(N)])
gens = [refl_root_perm(i) for i in perp]
grp = {np.arange(N).tobytes(): np.arange(N)}
front = [np.arange(N)]
while front:
    nf = []
    for g in front:
        for h in gens:
            x = h[g]
            if x.tobytes() not in grp: grp[x.tobytes()] = x; nf.append(x)
    front = nf
GRP = list(grp.values())
say("order of the pointwise stabiliser of tau_1..tau_4 in W(E8):", len(GRP))
fixV = all(all(int(g[i]) == i for i in inV) for g in GRP)
say("it fixes every root of V:", fixV)
res['stabiliser_order'] = len(GRP)
# orbits of compat structures
keyof = lambda r, T: (r, T.tobytes())
cset = {keyof(r, T): i for i, (r, T) in enumerate(compat)}
seen = set(); orbits = []
for i, (r, T) in enumerate(compat):
    if i in seen: continue
    orb = set()
    for g in GRP:
        gi = g[r]; Tn = transport(T, g)
        orb.add(cset[keyof(int(gi), Tn)])
    seen |= orb; orbits.append(sorted(orb))
say("orbits of the stabiliser on the compatible products:", [len(o) for o in orbits])
res['stabiliser_orbit_sizes'] = [len(o) for o in orbits]
# stabiliser of one structure inside GRP
r, T = compat[0]
st = sum(1 for g in GRP if int(g[r]) == r and (transport(T, g) == T).all())
say("elements of the stabiliser that preserve one compatible product:", st)
res['pointwise_stab_of_a_product'] = st

# ---- spine quaternion coordinates on V
u = lin(*[(Fr(1, 2), tau[j]) for j in tau])
t = {j: lin((1, tau[j]), (Fr(-1, 2), u)) for j in tau}
def qcoords(orient):
    ii = lin((1, t[1]), (1, t[2])); jj = lin((1, t[1]), (1, t[3])); kk = lin((1, t[1]), (1, t[4]))
    if orient == 'reflected': jj, kk = kk, jj
    return [u, ii, jj, kk]
def hamilton(x, y):
    a1, b1, c1, d1 = x; a2, b2, c2, d2 = y
    return (a1*a2 - b1*b2 - c1*c2 - d1*d2, a1*b2 + b1*a2 + c1*d2 - d1*c2, a1*c2 - b1*d2 + c1*a2 + d1*b2, a1*d2 + b1*c2 - c1*b2 + d1*a2)
tq = {}
for orient in ('as given', 'reflected'):
    basis = qcoords(orient)
    # check i^2 = -1 relation with t_j = (+-i +-j +-k)/2 : tau_1 coordinates
    tq[orient] = {i: tuple(ip8(R[i], b) for b in basis) for i in inV}
    say(orient, ": check tau_j as quaternions:", [tuple(str(ip8(tau[j], b)) for b in basis) for j in tau])
def qinv_scaled(x):   # x^{-1} = conj / |x|^2
    n = sum(c * c for c in x); return (x[0] / n, -x[1] / n, -x[2] / n, -x[3] / n)
twist = {}
for orient in tq:
    Q = tq[orient]; inv = {}
    for r0 in inV:
        for hand in ('x r^-1 y', 'y r^-1 x'):
            ok = True
            for a in inV:
                for b in inV:
                    x, y = Q[a], Q[b]
                    w = hamilton(hamilton(x, qinv_scaled(Q[r0])), y) if hand == 'x r^-1 y' else hamilton(hamilton(y, qinv_scaled(Q[r0])), x)
                    # w must equal Q of some root in V
                    tgt = [c for c in inV if all(Fr(Q[c][k]) == Fr(w[k]) for k in range(4))]
                    if not tgt: ok = False; break
                    inv[(r0, hand, a, b)] = tgt[0]
                if not ok: break
            twist[(orient, r0, hand)] = ok
say("twisted Hamilton products x r^-1 y close on the 24 roots of V:", Counter((k[0], k[2], v) for k, v in twist.items()))
# which compat products equal which twist
match = Counter()
for r, T in compat:
    for orient in tq:
        for hand in ('x r^-1 y', 'y r^-1 x'):
            if not twist[(orient, r, hand)]: continue
            Q = tq[orient]
            good = True
            for a in inV:
                for b in inV:
                    x, y = Q[a], Q[b]
                    w = hamilton(hamilton(x, qinv_scaled(Q[r])), y) if hand == 'x r^-1 y' else hamilton(hamilton(y, qinv_scaled(Q[r])), x)
                    if tuple(Fr(c) for c in w) != tuple(Fr(c) for c in Q[int(T[a, b])]): good = False; break
                if not good: break
            if good: match[(orient, hand)] += 1
say("compatible products equal to a twisted Hamilton product (counts by orientation, hand):", dict(match))
res['compat_equal_twist'] = {f"{k[0]} | {k[1]}": v for k, v in match.items()}

# ---- identity as a root: labels
def labels(i):
    v = R[i]
    c = charges.colour(v)
    return dict(root=list(v), colour=list(c), weak2=int(e8.pair(v, e8.node(1))), hyper=str(charges.hyper_A(v)), elec=str(charges.electric(v)),
                matter=bool(v[5] % 2 == 1), copy=base.copy_of(v), top=e8.top(v))
idroots = sorted(set(r for r, _ in compat))
say("identities occurring:", len(idroots))
neutral_higgs = set()
for j in (1, 2, 3, 4):
    for k in (1, 2, 3, 4):
        if j < k:
            neutral_higgs.add(IDX[tuple(int(x) for x in lin((1, tau[j]), (1, tau[k])))]); neutral_higgs.add(IDX[tuple(int(x) for x in lin((-1, tau[j]), (-1, tau[k])))])
say("neutral Higgs-shaped roots (+- (tau_j+tau_k)):", len(neutral_higgs), " in V:", all(i in Vset for i in neutral_higgs))
lab_counter = Counter()
for i in idroots:
    L = labels(i)
    kind = 'neutral Higgs-shaped' if i in neutral_higgs else 'family-changing (tau_j - tau_k)'
    lab_counter[(kind, tuple(L['colour']), L['weak2'], L['hyper'], L['elec'], L['matter'])] += 1
for k, v in sorted(lab_counter.items(), key=str): say("  identity class", k, "count", v)
res['identity_classes'] = [[list(map(str, k)), v] for k, v in lab_counter.items()]
res['identity_example'] = labels(idroots[0])
pickle.dump(dict(compat=compat, inV=inV, GRP=GRP), open('<local-path>', 'wb'))
json.dump(res, open('<local-path>', 'w'), default=str)
