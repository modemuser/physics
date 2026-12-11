"""run2137 part A: exact facts on E8 behind the sign question (all roots, exact integers).

A1  a meeting leaves the pair equal or opposite (run 2136's note, rechecked) and moves each chronon to a root at
    product +1 with its old state.
A2  the graph of a chronon's moves (roots joined when <a,a'> = +1): degree, triangles, connected, bipartite?
    If it has triangles, a chronon's own number of meetings between two given states has no fixed parity.
A3  the stabiliser of a root holds reflections (roots orthogonal to it), so eps(w) is not a function of (a, w a).
A4  mod 2: roots a, b are congruent mod 2E8 iff b = +-a (120 classes); the commutator sign of E8's lattice operators
    (-1)^<a,b> is -1 exactly for the pairs that may meet; after a meeting both chronons sit in the class of a + b.
A5  largest set of chronons that may all meet each other (pairwise product +-1): clique search on the 120 classes.
A6  the twisted group algebra of E8/2E8 (Frenkel-Kac sign eps, the regular representation, 256 x 256 integer
    matrices): for a largest clique the operators e_g anticommute pairwise and square to -1; with one i, pairs of them
    give modes c = (e_g + i e_g')/2 with c^2 = 0 and {c_j, c_k^dag} = delta_jk (checked exactly).
"""
import json, time, itertools
import numpy as np
from e8tab import R, NR, P, NEG, REFL, MEET, CARTAN

t0 = time.time()
out = {}

# A1
ok = True; cnt = {1: 0, -1: 0}
for i in range(NR):
    for j in range(NR):
        p = int(P[i, j])
        if abs(p) != 1:
            continue
        a2, b2 = REFL[i, j], REFL[j, i]
        cnt[p] += 1
        if p == 1 and not (b2 == NEG[a2]): ok = False
        if p == -1 and not (a2 == b2): ok = False
        if P[a2, i] != 1 or P[b2, j] != 1: ok = False
out['A1'] = dict(ordered_pairs=cnt, equal_or_opposite_after=ok,
                 each_moves_to_product_plus1_with_old_state=ok)

# A2
G1 = (P == 1)
deg = G1.sum(1)
A = G1.astype(np.int64)
tri = int(np.trace(A @ A @ A) // 6)
seen = {0}; fr = [0]
while fr:
    nf = []
    for x in fr:
        for y in np.nonzero(G1[x])[0]:
            if int(y) not in seen:
                seen.add(int(y)); nf.append(int(y))
    fr = nf
# parity of walks between two roots: walks of length L from a: (A^L)[a, b]; both parities reach every b?
M = np.eye(NR, dtype=np.int64); both = None
ev = np.zeros((NR, NR), bool); od = np.zeros((NR, NR), bool)
for L in range(1, 7):
    M = (M @ A > 0).astype(np.int64)
    if L % 2: od |= M > 0
    else: ev |= M > 0
out['A2'] = dict(degree=sorted(set(deg.tolist())), triangles=tri, connected=len(seen) == NR,
                 bipartite=False if tri > 0 else None,
                 every_ordered_pair_joined_by_walks_of_both_parities_up_to_6=bool((ev & od).all()))

# A3
orth = (P == 0).sum(1)
out['A3'] = dict(roots_orthogonal_to_each_root=sorted(set(orth.tolist())),
                 reflections_fixing_each_root=sorted(set((orth // 2).tolist())))

# A4
cls = {}
for i in range(NR):
    key = tuple(int(x) % 2 for x in R[i])
    cls.setdefault(key, []).append(i)
pairs_ok = all(len(v) == 2 and NEG[v[0]] == v[1] for v in cls.values())
odd = (P % 2 != 0)
meet_iff_odd = bool((odd == MEET).all())
after_ok = True
for i in range(NR):
    for j in range(NR):
        if MEET[i, j]:
            s = (R[i] + R[j]) % 2
            if not ((R[REFL[i, j]] % 2 == s).all() and (R[REFL[j, i]] % 2 == s).all()):
                after_ok = False
out['A4'] = dict(classes=len(cls), each_class_is_a_root_and_its_opposite=pairs_ok,
                 may_meet_iff_commutator_sign_minus1=meet_iff_odd,
                 after_meeting_both_in_class_of_a_plus_b=after_ok)

# A5: max clique on the 120 classes with odd adjacency
reps = [v[0] for v in cls.values()]
Godd = odd[np.ix_(reps, reps)]
n = len(reps)
nbr = [set(np.nonzero(Godd[k])[0].tolist()) for k in range(n)]
best = []
def bk(Rset, Pset, Xset):
    global best
    if not Pset and not Xset:
        if len(Rset) > len(best): best = list(Rset)
        return
    if len(Rset) + len(Pset) <= len(best):
        return
    u = max(Pset | Xset, key=lambda v: len(nbr[v] & Pset))
    for v in list(Pset - nbr[u]):
        bk(Rset + [v], Pset & nbr[v], Xset & nbr[v])
        Pset = Pset - {v}; Xset = Xset | {v}
bk([], set(range(n)), set())
clique = [reps[k] for k in best]
# count maximum cliques through the first class (quick: all maximal cliques of max size containing rep 0)
out['A5'] = dict(max_mutually_meetable=len(clique), example=[R[i].tolist() for i in clique],
                 gram=P[np.ix_(clique, clique)].tolist())

# A6: twisted group algebra of L/2L, eps bimultiplicative on simple roots
# eps(a_i, a_j) = -1 if i == j or (i < j and C_ij = -1), else +1  ->  eps(a,b) = (-1)^{a^T B b}, B upper part
B = np.zeros((8, 8), dtype=np.int64)
for i in range(8):
    B[i, i] = 1
    for j in range(i + 1, 8):
        if CARTAN[i, j] == -1: B[i, j] = 1
def eps(x, y): return -1 if (np.asarray(x) @ B @ np.asarray(y)) % 2 else 1
# check eps(a,b) eps(b,a) = (-1)^<a,b> on all root pairs (mod 2 classes)
comm_ok = all(eps(R[i], R[j]) * eps(R[j], R[i]) == (-1) ** int(P[i, j] % 2) for i in range(NR) for j in range(NR))
vecs = list(itertools.product((0, 1), repeat=8)); vidx = {v: k for k, v in enumerate(vecs)}
def op(x):
    """left multiplication by e_x on the 256 basis vectors e_y: e_x e_y = eps(x, y) e_{x+y}."""
    Mx = np.zeros((256, 256), dtype=np.int64)
    for y in vecs:
        z = tuple((a + b) % 2 for a, b in zip(x, y))
        Mx[vidx[z], vidx[y]] = eps(x, y)
    return Mx
ops = [op(tuple(int(v) % 2 for v in R[i])) for i in clique]
I = np.eye(256, dtype=np.int64)
sq = all((g @ g == -I).all() for g in ops)
anti = all((ops[a] @ ops[b] + ops[b] @ ops[a] == 0).all() for a in range(len(ops)) for b in range(a + 1, len(ops)))
# modes from the first eight: c_k = (g_{2k} + i g_{2k+1})/2; gamma = e_g squares to -1, so hermitian Gamma = i e_g
# work with 2c = G_a + i G_b as complex integer matrices; check (2c)^2 = 0 and {2c_j, (2c_k)^dag} = 4 delta I
Gs = [1j * g.astype(complex) for g in ops]          # Gamma_g = i e_g: Gamma^2 = +1, Gamma^dag = Gamma (e_g real orthogonal, antisymmetric)
herm = all(np.allclose(G.conj().T, G) for G in Gs)
cs = [Gs[2 * k] + 1j * Gs[2 * k + 1] for k in range(len(Gs) // 2)]
nil = all(np.abs(c @ c).max() == 0 for c in cs)
car = True
for j in range(len(cs)):
    for k in range(len(cs)):
        X = cs[j] @ cs[k].conj().T + cs[k].conj().T @ cs[j]
        target = 4 * np.eye(256) if j == k else 0 * np.eye(256)
        if np.abs(X - target).max() != 0: car = False
        Y = cs[j] @ cs[k] + cs[k] @ cs[j]
        if np.abs(Y).max() != 0: car = False
out['A6'] = dict(commutator_sign_is_minus1_to_product=comm_ok, clique_ops_square_to_minus1=sq,
                 clique_ops_pairwise_anticommute=anti, Gamma_hermitian=herm, modes=len(cs),
                 c_squared_zero=nil, CAR_exact=car,
                 note='(2c)^2 = 0 and {2c_j,(2c_k)^dag} = 4 delta_jk exactly (entries are Gaussian integers)')
out['secs'] = round(time.time() - t0, 2)
json.dump(out, open('<local-path>', 'w'), indent=1)
print(json.dumps(out, indent=1))
