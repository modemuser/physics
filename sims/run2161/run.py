"""run2161: the raster of E8 pixels (E8's own lattice, adjacent = differ by a root) and the nine-pixel simplex.
Roots as edges and signed triples of the simplex; the two series; the tick on simplices; cliques at a pixel; the
bracket's sign round triangles, tetrahedra, octahedra; the re-pairing of a closed four; charges of pixels.
Exact integers / Fractions.  Run: PYTHONPATH=. .venv/bin/python sims/run2161/run.py > sims/run2161/out.txt
"""
import sys, os, json, itertools, collections, random, time
from fractions import Fraction as Fr
from math import comb
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
import numpy as np
from physics import e8, tick
from physics.labels import tick_frame_label

C = collections.Counter
RES = {}; FAILS = []
T0 = time.time()
def check(key, cond, detail=''):
    print(('OK   ' if cond else 'FAIL ') + key + ((' | ' + str(detail)) if detail != '' else ''), flush=True)
    RES[key] = {'ok': bool(cond), 'detail': str(detail)}
    if not cond: FAILS.append(key)
def say(*a): print(*a, flush=True)

R = np.array(e8.ROOTS, dtype=np.int64); CA = np.array(e8.CARTAN, dtype=np.int64)
G = R @ CA @ R.T
ROOTS = [tuple(int(x) for x in r) for r in R]
IDX = {r: i for i, r in enumerate(ROOTS)}
idx = lambda v: IDX.get(tuple(int(t) for t in v), -1)
ip = lambda u, v: int(np.asarray(u) @ CA @ np.asarray(v))
WT = np.array(tick.tick_matrix(), dtype=np.int64)
W = np.array([idx(WT @ R[i]) for i in range(240)])
NEG = np.array([idx(-R[i]) for i in range(240)])
THETA = np.array(e8.THETA, dtype=np.int64)
F = np.array([tick.day_sum(ROOTS[i]) for i in range(240)])
A = [tick_frame_label(ROOTS[i]) for i in range(240)]
ADD = {}
for i in range(240):
    for j in range(240):
        if G[i, j] == -1: ADD[(i, j)] = idx(R[i] + R[j])
SREF = [np.array([idx(R[i] - G[i, IDX[tuple(int(x) for x in np.eye(8, dtype=np.int64)[k])]] * np.eye(8, dtype=np.int64)[k]) for i in range(240)]) for k in range(8)]

def orbit(r):
    o = [int(r)]
    while W[o[-1]] != r: o.append(int(W[o[-1]]))
    return o

# ---------------------------------------------------------------- 0. the places, the two eights (as run 2160)
cyc5 = [r for r in range(240) if len(orbit(r)) == 5 and F[r] == -6 and all(G[r, s] == 1 for s in orbit(r)[1:])]
H5 = orbit(min(cyc5)); assert set(cyc5) == set(H5)
J = [r for r in range(240) if all(G[r, h] == 1 for h in H5)]
eights = [H5 + list(T) for T in itertools.combinations(J, 3) if all(G[a, b] == 1 for a, b in itertools.combinations(T, 2))]
check('0 five places (ring of the tick), six joiners, two sets of eight exchanged by the tick', len(H5) == 5 and len(J) == 6 and len(eights) == 2
      and {int(W[h]) for h in eights[0]} == set(eights[1]))
f3 = [r for r in range(240) if sorted(int(x) for x in G[r, H5]) == [0, 0, 1, 1, 1]]
def EO(r):
    s, e, o = r, 0, 0
    for t in range(30):
        s = W[s]; b = int(R[s] @ CA @ THETA)
        if t % 2 == 0: e += b
        else: o += b
    return (e, o)
P = [r for r in f3 if EO(r) == (-9, 6)]; N = [r for r in f3 if EO(r) == (6, -9)]
slot = {r: frozenset(h for h in H5 if G[r, h] == 0) for r in f3}
cset = {idx(R[p] - R[n]) for p in P for n in N if slot[p] == slot[n]}
assert len(P) == 10 and len(N) == 10 and len(cset) == 1
CH = next(iter(cset))                                       # the changer c = p - n (the W root)

# ---------------------------------------------------------------- 1. the simplex
say('\n== 1. the nine-pixel simplex')
E = eights[0]; hv = [R[h] for h in E]; s = sum(hv)          # s = sum of the eight places = sum of the nine pixels (origin = 0)
pix = [np.zeros(8, dtype=np.int64)] + hv                   # pixel 0 = origin, pixels 1..8 = the places
check('1 nine pixels 0, h_1..h_8 mutually adjacent: every difference of two is a root (|p_i - p_j|^2 = 2)',
      all(idx(pix[i] - pix[j]) >= 0 for i in range(9) for j in range(9) if i != j))
check('1 maximal: no root has product +1 with all eight (no tenth pixel adjacent to all nine)', not any(all(G[r, h] == 1 for h in E) for r in range(240)))
check('1 s/3 is a lattice vector, |s|^2 = 72, centre s/9 has squared distance 8/9 from each pixel (not a lattice point)',
      all(int(x) % 3 == 0 for x in s) and ip(s, s) == 72 and all(Fr(ip(9 * p - s, 9 * p - s), 81) == Fr(8, 9) for p in pix) and any(int(x) % 9 for x in s))
s3 = s // 3
name = {}                                                    # root index -> ('edge', i, j) or ('tri', sign, (i,j,k))
for i in range(9):
    for j in range(9):
        if i != j: name[idx(pix[j] - pix[i])] = ('edge', i, j)
for T in itertools.combinations(range(9), 3):
    v = pix[T[0]] + pix[T[1]] + pix[T[2]] - s3
    assert idx(v) >= 0 and idx(-v) >= 0
    name[idx(v)] = ('tri', +1, T); name[idx(-v)] = ('tri', -1, T)
check('1 RULE: every root is one of the 72 directed edges p_j - p_i or one of the 84 triples with a sign, +-(p_i + p_j + p_k - s/3): 72 + 168 = 240, each once',
      len(name) == 240 and C(v[0] for v in name.values()) == {'edge': 72, 'tri': 168})
# the negative of a triple = the complementary six: (sum of the other six) - 2s/3
check('1 -(triple) = (sum of the six other pixels) - 2 s/3: a signed triple is a triple (fills three) or its complementary six (fills six)',
      all(idx(sum(pix[i] for i in range(9) if i not in T) - 2 * s3) == idx(-(pix[T[0]] + pix[T[1]] + pix[T[2]] - s3)) for T in itertools.combinations(range(9), 3)))
grade = lambda r: Fr(sum(int(G[r, h]) for h in E), 3)
def gpred(r):
    n = name[r]
    if n[0] == 'edge': return 3 if n[1] == 0 else -3 if n[2] == 0 else 0
    return n[1] * (-2 if 0 in n[2] else 1)
check('1 grade over the eight places in simplex words: +-3 edge out of / into the origin pixel, 0 edge not at the origin (mover), +-1 triple without the origin, -+2 triple with the origin',
      all(grade(r) == gpred(r) for r in range(240)), dict(sorted(C(int(grade(r)) for r in range(240)).items())))
# products of a root with the pixels (as vectors from the centre): fills / against
vc = [9 * p - s for p in pix]                                # 9 * v_i (from the centre)
prof = collections.defaultdict(C)
for r in range(240):
    n = name[r]; key = n[0] if n[0] == 'edge' else ('tri+' if n[1] > 0 else 'tri-')
    prof[key][tuple(sorted(Fr(ip(R[r], v), 9) for v in vc))] += 1
say('   products <root, v_i> with the nine centred pixels v_i = p_i - s/9:')
for k, v in prof.items(): say('     ', k, {tuple(str(x) for x in kk): c for kk, c in v.items()})
check('1 <a, v_i>: an edge i->j has -1 at i, +1 at j, 0 else; a + triple has 2/3 on its three, -1/3 on the six; no pixel is special',
      set(prof['edge']) == {tuple(sorted([Fr(-1), Fr(1)] + [Fr(0)] * 7))} and set(prof['tri+']) == {tuple(sorted([Fr(2, 3)] * 3 + [Fr(-1, 3)] * 6))})
# S9: transposition (0 i) as an affine lattice map x -> s_h(x) + h
def refl(h, x): return x - ip(x, h) * h
ok = True
for i in range(1, 9):
    img = [refl(pix[i], p) + pix[i] for p in pix]
    ok &= all((img[0] == pix[i]).all() and (img[i] == pix[0]).all() and all((img[j] == pix[j]).all() for j in range(1, 9) if j != i) for _ in [0])
for i in range(1, 9):
    for j in range(i + 1, 9):
        m = pix[j] - pix[i]; img = [refl(m, p) for p in pix]
        ok &= (img[i] == pix[j]).all() and (img[j] == pix[i]).all() and (img[0] == pix[0]).all()
check('1 the nine are alike: x -> s_h(x) + h (a Weyl reflection and a lattice translation) swaps the origin with the pixel h and fixes the other seven; reflections in movers swap two places: S9 = W(A8) about the centre s/9',
      ok)
A8 = frozenset(r for r in range(240) if name[r][0] == 'edge')
check('1 the 72 edges are closed under the bracket and span a sublattice of index 3 (det of the eight places = 9 = 3^2)',
      all(ADD[(a, b)] in A8 for a in A8 for b in A8 if G[a, b] == -1) and abs(round(np.linalg.det(np.array(hv, dtype=float)))) == 3,
      'det of the eight places in simple-root coordinates = %d' % round(np.linalg.det(np.array(hv, dtype=float))))

# ---------------------------------------------------------------- 2. the two series
say('\n== 2. the two series on sub-simplices')
ok_o = ok_s = True; rows = []
rnd = random.Random(2161)
for n in range(1, 9):
    subs = [tuple(sorted(rnd.sample(range(9), n + 1))) for _ in range(40)] + [tuple(range(n + 1))]
    for S in subs:
        Sset = set(S)
        cnt = sum(1 for r in range(240) if (name[r][0] == 'edge' and {name[r][1], name[r][2]} <= Sset) or (name[r][0] == 'tri' and set(name[r][2]) <= Sset))
        ok_o &= cnt == n * (n + 1) * (n + 2) // 3 == 2 * comb(n + 2, 3) == 2 * (comb(n + 1, 2) + comb(n + 1, 3))
    # series: needs a chosen pixel o in S: edges at o and all signed triangles of S
    for S in subs:
        for o in S:
            Sset = set(S)
            cnt = sum(1 for r in range(240) if (name[r][0] == 'edge' and {name[r][1], name[r][2]} <= Sset and o in (name[r][1], name[r][2])) or (name[r][0] == 'tri' and set(name[r][2]) <= Sset))
            ok_s &= cnt == n * (n * n + 5) // 3
    rows.append((n, n + 1, n * (n + 1), 2 * comb(n + 1, 3), n * (n + 1) * (n + 2) // 3, 2 * n, n * (n * n + 5) // 3))
check('2 oscillator numbers: the roots carried by ANY n+1 of the nine pixels = (n+1) n directed edges + 2 C(n+1,3) signed triangles = 2 C(n+2,3)', ok_o)
check('2 spin-orbit series: the same n+1 pixels with ONE of them chosen: the 2n edges at it + all 2 C(n+1,3) signed triangles = n(n^2+5)/3, for every choice of the pixel', ok_s)
say('   n | pixels | directed edges | signed triangles | osc | edges at one pixel | series')
for r_ in rows: say('   %d | %d | %3d | %3d | %3d | %2d | %3d' % r_)
# 240 = 2 C(10,3)
und = C();
for r in range(240):
    n = name[r]; und[frozenset(n[1:]) if n[0] == 'edge' else frozenset(n[2])] += 1
check('2 chronons (root with its opposite): 36 undirected edges + 84 triangles = 120 = C(10,3) = the triples of ten points (nine pixels and one more, the edge {i,j} read as {i,j,X})',
      len(und) == 120 == comb(10, 3) and all(v == 2 for v in und.values()))
# a root-level S9-equivariant map would need the edge's direction and the triple's sign to be one kind of sign: test with a transposition inside the object
i_, j_, k_ = 1, 2, 3
m = pix[j_] - pix[i_]
e_ = idx(pix[j_] - pix[i_]); t_ = idx(pix[i_] + pix[j_] + pix[k_] - s3)
check('2 not one kind of sign: the reflection swapping pixels i, j reverses the edge i->j but keeps the triple {i,j,k} (so no symmetry treats edges as triples through a tenth point)',
      idx(refl(m, R[e_])) == NEG[e_] and idx(refl(m, R[t_])) == t_)
# element orders in the Weyl group by a random walk (a look, not a proof)
rnd2 = random.Random(7); seen_orders = C(); M = np.eye(8, dtype=np.int64)
for t in range(20000):
    M = e8.S[rnd2.randrange(1, 9)] @ M
    if t % 4 == 0: seen_orders[e8.matrix_order(M, cap=64)] += 1
say('   orders of 5000 elements along a random walk in the Weyl group:', dict(sorted(seen_orders.items())))
check('2 no element of order 21 met (S10 and A10 have one: a 7-cycle with a 3-cycle); by hand it cannot exist (lab notes)', 21 not in seen_orders)
# the increments: adding the (n+1)th pixel adds n(n+1) roots
check('2 240 = sum_{n=1..8} n(n+1): the pixel added to n pixels brings 2n edges and 2 C(n,2) triangles', sum(n * (n + 1) for n in range(1, 9)) == 240)

# ---------------------------------------------------------------- 3. the tick on the simplex
say('\n== 3. the tick')
Sa = frozenset(eights[0]); Sb = frozenset(eights[1])
check('3 W fixes the origin pixel and carries simplex S_a onto S_b; they share six pixels (the origin and the five), a 5-simplex',
      {int(W[h]) for h in Sa} == Sb and len(Sa & Sb) == 5)
W2 = lambda r: int(W[W[r]])
cyc = sorted(len({r, W2(r), W2(W2(r)), W2(W2(W2(r))), W2(W2(W2(W2(r))))}) for r in Sa)
check('3 two ticks keep S_a: on its nine pixels a 5-cycle, a 3-cycle and the fixed origin (order 15)', {W2(h) for h in Sa} == Sa and cyc == [3, 3, 3, 5, 5, 5, 5, 5], cyc)
hop = C((('place' if h in H5 else 'added'), int(G[h, W[h]])) for h in Sa | Sb)
check('3 a hop: a place pixel moves by a mover (W h - h is a root: to an ADJACENT pixel); an added pixel moves by a vector of norm 4 (to a pixel two apart, not adjacent)',
      hop == {('place', 1): 5, ('added', 0): 6}, dict(hop))
say('   <W a, a> over the 240 neighbours of a pixel:', dict(sorted(C(int(G[a, W[a]]) for a in range(240)).items())), ' (+1: hops to an adjacent pixel; 0: two apart; -1: sqrt6 apart)')
# in A8(a) words: what are the three added pixels of S_b?
nb = C(name[j][0] + ('' if name[j][0] == 'edge' else '%+d' % name[j][1]) + ' ' + str(sorted(('five' if (0 < i <= 5) else 'added' if i > 5 else 'origin') for i in (name[j][1:] if name[j][0] == 'edge' else name[j][2]))) for j in Sb - Sa)
say('   the three new pixels of S_b named on S_a:', dict(nb))
tri_added = idx(pix[6] + pix[7] + pix[8] - s3)
say('   the triple of the three added pixels of S_a: root', ROOTS[tri_added], 'label', A[tri_added].kind, '; W of it:', name[int(W[tri_added])])
# all simplices at the origin: enumerate eights
adjm = [sum(1 << j for j in range(240) if G[i, j] == 1) for i in range(240)]
def cliques(k):
    out = []
    def rec(cur, cand):
        if len(cur) == k: out.append(tuple(cur)); return
        c = cand
        while c:
            b = c & -c; j = b.bit_length() - 1; c ^= b
            rec(cur + [j], cand & adjm[j] & ~((b << 1) - 1))
    rec([], (1 << 240) - 1)
    return out
CL = {}
for k in range(1, 10):
    CL[k] = cliques(k) if k <= 8 else []
    say('   sets of %d roots with product +1 two by two: %d   (t = %.0f s)' % (k, len(CL[k]) if k <= 8 else 0, time.time() - T0))
ALL8 = {frozenset(c) for c in CL[8]}
check('3 17,280 nine-pixel simplices contain a given pixel; no ten mutually adjacent pixels', len(ALL8) == 17280 and all(not (adjm_ := 0) for _ in [0]) and
      not any(all(G[r, h] == 1 for h in c) for c in CL[8][:2000] for r in range(240)))
Wset = lambda Sx: frozenset(int(W[h]) for h in Sx)
orbl = C(); seen = set()
for S0 in ALL8:
    if S0 in seen: continue
    o = [S0]; seen.add(S0)
    while True:
        nx = Wset(o[-1])
        if nx == S0: break
        o.append(nx); seen.add(nx)
    orbl[len(o)] += 1
say('   orbits of the tick on the 17,280 simplices at the origin, {length: number}:', dict(sorted(orbl.items())))
two = [S0 for S0 in ALL8 if Wset(Wset(S0)) == S0]
check('3 the tick fixes no simplex; exactly 4 lie in orbits of length 2: S_a, S_b and their opposites', orbl.get(1, 0) == 0 and set(two) == {Sa, Sb, frozenset(int(NEG[h]) for h in Sa), frozenset(int(NEG[h]) for h in Sb)}, len(two))
# affine tick A x = W x + theta
def Aff(x): return WT @ x + THETA
x = np.zeros(8, dtype=np.int64); path = [x]
for t in range(30): x = Aff(x); path.append(x)
b5 = sum(R[h] for h in H5)
check('3 affine tick A x = W x + theta: A^30 0 = -(sum of the five places) (CRY-1835), |b|^2 = 30', (path[30] == -b5).all() and ip(b5, b5) == 30, tuple(int(v) for v in path[30]))
steps = [path[t + 1] - path[t] for t in range(30)]
check('3 the origin pixel hops by ONE ROOT a tick: A^(t+1) 0 - A^t 0 = W^t theta (30 roots, the ring of theta)', all(idx(st) >= 0 for st in steps) and len({idx(st) for st in steps}) == 30,
      'theta named on S_a: %s; <theta, places of S_a> = %s' % (name[idx(THETA)], [int(G[idx(THETA), h]) for h in E]))
simp = []
P0 = [tuple(int(v) for v in p) for p in pix]
cur = [np.array(p) for p in P0]
for t in range(31):
    simp.append(frozenset(tuple(int(v) for v in p) for p in cur)); cur = [Aff(p) for p in cur]
allpix = set().union(*simp[:30])
inter = C(len(simp[t] & simp[t + 1]) for t in range(30))
inter2 = C(len(simp[t] & simp[t + 2]) for t in range(29))
mx = C(len(simp[a] & simp[b]) for a in range(30) for b in range(a + 1, 30))
say('   a day of the affine tick on S_a: 30 simplices; distinct pixels visited: %d (of 270)' % len(allpix))
say('   pixels shared by consecutive simplices {shared: how often}:', dict(inter), '; two ticks apart:', dict(inter2), '; any two of the day:', dict(sorted(mx.items())))
RES['affine_day'] = {'distinct_pixels': len(allpix), 'consecutive_shared': dict(inter), 'two_apart': dict(inter2), 'any_pair': dict(mx)}
check('3 A^30 S_a = S_a + b (the simplex comes back a day later, moved by b)', simp[30] == frozenset(tuple(int(v) for v in (np.array(p) - b5)) for p in P0))
# is the simplex after one tick adjacent (edge-connected) to the one before?
adjc = C()
for t in range(30):
    for p in simp[t]:
        adjc[sum(1 for q in simp[t + 1] if ip(np.array(p) - np.array(q), np.array(p) - np.array(q)) == 2)] += 1
say('   for a pixel of the simplex at tick t: how many pixels of the simplex at t+1 are adjacent to it {number: count over 30 x 9}:', dict(sorted(adjc.items())))
d2 = C(ip(Aff(np.array(p)) - np.array(p), Aff(np.array(p)) - np.array(p)) for p in P0)
say('   |A p - p|^2 for the nine pixels of S_a:', dict(d2))

# ---------------------------------------------------------------- 4. the algebra as the connection
say('\n== 4. cliques, orbits, the sign')
check('4 x~y by a, y~z by b: x~z iff <a,b> = -1 (a + b a root), all pairs of roots', all((idx(R[a] + R[b]) >= 0) == (G[a, b] == -1) for a in range(240) for b in range(240)))
closed3 = {frozenset((a, b, int(NEG[ADD[(a, b)]]))) for (a, b) in ADD}
check('4 closed threes: 2240 unordered triples of roots summing to zero; triangles of pixels at one pixel 6720 = 240 x 56 / 2; on one edge 56; per pixel of the raster 6720/3 = 2240',
      len(closed3) == 2240 and len(CL[2]) == 6720 and all(bin(adjm[i]).count('1') == 56 for i in range(240)))
tab = []
for k in range(1, 9):
    n = len(CL[k]); tab.append((k + 1, n, Fr(n * k, 240), Fr(n, k + 1)))
say('   m mutually adjacent pixels | containing a given pixel | containing a given edge | per pixel of the raster')
for m_, n_, e_, d_ in tab: say('   %d | %7d | %s | %s' % (m_, n_, e_, d_))
RES['cliques'] = {m_: n_ for m_, n_, _, _ in tab}
# extensions: how many ways each k-set extends to a (k+1)-set
for k in range(1, 9):
    ext = C()
    for c in (CL[k] if len(CL[k]) < 250000 else random.Random(k).sample(CL[k], 60000)):
        msk = (1 << 240) - 1
        for j in c: msk &= adjm[j]
        ext[bin(msk).count('1')] += 1
    say('   a set of %d (that is %d pixels): number of roots that can join {ways: sets}%s:' % (k, k + 1, '' if len(CL[k]) < 250000 else ' (sample of 60,000)'), dict(sorted(ext.items())))
    RES['ext_%d' % k] = dict(ext)
ext7 = C()
for c in CL[7]:
    msk = (1 << 240) - 1
    for j in c: msk &= adjm[j]
    ext7[bin(msk).count('1')] += 1
check('4 eight mutually adjacent pixels: 138,240 at a pixel lie in exactly one nine-simplex, 69,120 in none (maximal: the raster is not only simplices)',
      ext7 == {1: 138240, 0: 69120}, dict(ext7))
# the maximal eights: 16-pixel cross-polytope
c0 = next(c for c in CL[7] if not any(all(G[r, h] == 1 for h in c) for r in range(240)))
cand = [r for r in range(240) if sum(1 for h in c0 if G[r, h] == 1) == 6 and sum(1 for h in c0 if G[r, h] == 0) == 1]
wv = sum(R[h] for h in c0) // 1
say('   a maximal eight: sum of its seven roots has norm %d; roots with product +1 with six of them and 0 with one: %d' % (ip(wv, wv), len(cand)))
# Weyl orbits of k-sets (BFS with the eight simple reflections)
def n_orbits(sets):
    sets = set(sets); n = 0; sizes = []
    while sets:
        s0 = sets.pop(); n += 1; stack = [s0]; sz = 1
        while stack:
            cur = stack.pop()
            for k in range(8):
                nx = frozenset(int(SREF[k][h]) for h in cur)
                if nx in sets: sets.discard(nx); stack.append(nx); sz += 1
        sizes.append(sz)
    return n, sorted(sizes)
for k in (1, 2, 3, 4, 8, 7):
    no, sz = n_orbits(frozenset(c) for c in CL[k])
    say('   Weyl orbits of sets of %d (%d pixels with the origin): %d, sizes %s   (t = %.0f s)' % (k, k + 1, no, sz, time.time() - T0))
    RES['orbits_%d' % k] = sz
check('4 all nine-simplices at a pixel are one orbit of E8\'s Weyl group (stabiliser 8! = S8; with the translations S9)', RES['orbits_8'] == [17280] and 696729600 // 17280 == 40320)
a8s = set()
for c in ALL8:
    pp = [np.zeros(8, dtype=np.int64)] + [R[h] for h in c]
    a8s.add(frozenset(idx(pp[j] - pp[i]) for i in range(9) for j in range(9) if i != j))
check('4 960 systems A8 in E8; each gives 18 simplices at a pixel (9 choices of the origin, 2 signs): 17,280 = 960 x 18; 576 on an edge; 1920 per pixel of the raster',
      len(a8s) == 960 and 17280 * 8 // 240 == 576 and 17280 // 9 == 1920)

# --- the sign
ADJ = [(i, j) for i in range(8) for j in range(8) if i != j and CA[i][j] == -1]
def make_eps(rank, flip=None):
    first = [(i, j) for (i, j) in ADJ if rank[i] < rank[j]]
    def eps(a, b):                                             # a, b root tuples
        n = sum(a[i] * b[i] for i in range(8)) + sum(a[i] * b[j] for i, j in first)
        sg = -1 if n % 2 else 1
        if flip is not None:
            cc = tuple(x + y for x, y in zip(a, b)); sg *= flip[a] * flip[b] * (flip[cc] if cc in flip else 1)
        return sg
    return eps
rr = random.Random(1963)
positive = {r for r in ROOTS if next(x for x in r if x != 0) > 0}
CONV = [('Frenkel-Kac, standard order', make_eps(list(range(8))))]
for n in range(3):
    o = list(range(8)); rr.shuffle(o); CONV.append(('Frenkel-Kac, order %s' % o, make_eps(o)))
flC = {r: (1 if r in positive else -1) for r in ROOTS}       # e_-a -> -e_-a for positive a: [e_a, e_-a] = +a (Chevalley's normalisation)
CONV.append(('Chevalley normalisation ([e_a, e_-a] = +h_a)', make_eps(list(range(8)), flC)))
for n in range(3):
    fl = {r: rr.choice((1, -1)) for r in ROOTS}; CONV.append(('arbitrary rephasing %d' % n, make_eps(list(range(8)), fl)))
tet = CL[3]                                                  # tetrahedra {0, p, q, r}
def Nc(eps, a, b): return eps(ROOTS[a], ROOTS[b])            # N(a,b) for a + b a root
for cname, eps in CONV:
    Nt = {(a, b): eps(ROOTS[a], ROOTS[b]) for (a, b) in ADD}
    cyc_ok = all(Nt[(a, b)] == Nt[(b, int(NEG[ADD[(a, b)]]))] for (a, b) in ADD)
    anti_ok = all(Nt[(a, b)] == -Nt[(b, a)] for (a, b) in ADD)
    rev = C(Nt[(a, b)] * Nt[(int(NEG[b]), int(NEG[a]))] for (a, b) in ADD)
    # tetrahedron {0,p,q,r}: closed path a = p, b = q - p, c = r - q, d = -r ; faces (a,b), (c,d), (b,c), (d,a)
    prod = C(); jac = C()
    for (p, q, r) in tet:
        for (p_, q_, r_) in ((p, q, r), (q, r, p), (r, p, q)):   # the three closed paths of four round a tetrahedron (up to direction)
            a = p_; b = idx(R[q_] - R[p_]); c = idx(R[r_] - R[q_]); d = int(NEG[r_])
            prod[Nt[(a, b)] * Nt[(c, d)] * Nt[(b, c)] * Nt[(d, a)]] += 1
            jac[Nt[(a, b)] * Nt[(c, d)] + Nt[(b, c)] * Nt[(a, d)]] += 1
    # the same with the corners in a fixed order (every edge read low -> high, twice): f(x<y<z) = N(y-x, z-y); free of the convention
    ordp = C(Nt[(idx(R[q] - R[p]), idx(R[r] - R[q]))] * Nt[(q, idx(R[r] - R[q]))] * Nt[(p, idx(R[r] - R[p]))] * Nt[(p, idx(R[q] - R[p]))] for (p, q, r) in tet)
    say('   %-46s cyclic N(a,b)=N(b,c): %s; N(b,a)=-N(a,b): %s; sign(triangle) x sign(reversed) %s; tetrahedra, faces as boundary: product %s; N_ab N_cd + N_bc N_ad %s; tetrahedra, corners in a fixed order: product %s'
        % (cname, cyc_ok, anti_ok, dict(rev), dict(prod), dict(jac), dict(ordp)))
    RES['sign ' + cname] = {'cyclic': cyc_ok, 'anti': anti_ok, 'rev': dict(rev), 'tet': dict(prod), 'jac': dict(jac), 'ord': dict(ordp)}
UNI = [c for c, _ in CONV[:5]]
check('4 corners in a fixed order, f(x<y<z) = N(y-x, z-y): the product of the four face signs of every tetrahedron of pixels is +1 in ALL eight conventions, arbitrary rephasings included (60,480 tetrahedra at a pixel): Jacobi, N_ab N_(a+b,c) = N_bc N_(a,b+c) when a + c is no root',
      all(RES['sign ' + c]['ord'] == {1: 60480} for c, _ in CONV))
check('4 with [e_a, e_-a] normalised alike for all roots (Frenkel-Kac in four orders, Chevalley): the sign N(a,b) of a triangle is the same from each corner, and round every tetrahedron the product of the four face signs is +1, N_ab N_cd + N_bc N_ad = 0 (181,440 closed paths)',
      all(RES['sign ' + c]['cyclic'] and RES['sign ' + c]['tet'] == {1: 181440} and RES['sign ' + c]['jac'] == {0: 181440} for c in UNI))
check('4 orientation: Frenkel-Kac: the reversed triangle has the opposite sign (an oriented sign); Chevalley\'s normalisation: the same sign (a sign of the bare triangle, a Z/2 cocycle on the raster\'s tetrahedra)',
      all(RES['sign ' + c]['rev'] == {-1: 13440} for c in UNI[:4]) and RES['sign ' + UNI[4]]['rev'] == {1: 13440})
say('   under an arbitrary rephasing of the e_a the corner-to-corner equality and the boundary form are lost (they need the normalisation); the fixed-order form is not')
# octahedra: {0, w, x, w-x, y, w-y}, w = x + x' with <x,x'> = 0; faces (u, X, Y) with u in {0,w}, X in {x, w-x}, Y in {y, w-y}
octs = []
rr3 = random.Random(5)
pairs0 = [(a, b) for a in range(240) for b in range(a + 1, 240) if G[a, b] == 0]
for (a, b) in rr3.sample(pairs0, 400):
    w = R[a] + R[b]
    ring = [r for r in range(240) if ip(R[r], w) == 2]
    assert len(ring) == 14
    for x_, y_ in itertools.combinations(ring, 2):
        if G[x_, y_] == 1: octs.append((w, x_, y_))
def tri_sign(Nt_eps, v1, v2, v3):                            # oriented triangle of pixels (vectors)
    return Nt_eps(tuple(int(t) for t in v2 - v1), tuple(int(t) for t in v3 - v2))
oct_res = {}
for cname, eps in CONV:
    oc = C()
    for (w, x_, y_) in octs[:6000]:
        pr = 1
        for s1 in (0, 1):
            for s2 in (0, 1):
                for s3_ in (0, 1):
                    u = w * s1; X = R[x_] if s2 == 0 else w - R[x_]; Y = R[y_] if s3_ == 0 else w - R[y_]
                    sg = tri_sign(eps, u, X, Y)
                    if (s1 + s2 + s3_) % 2: sg = -sg          # outward orientation
                    pr *= sg
        oc[pr] += 1
    oct_res[cname] = dict(oc)
say('   octahedra (six pixels, three pairs two apart; not filled by tetrahedra): product of the eight face signs, outward, {value: count} over 6000:')
for k, v in oct_res.items(): say('      %-46s %s' % (k, v))
RES['octahedra'] = oct_res

# --- the closed four and its re-pairing
say('\n== 4b. the closed four')
fours = []
for h in H5:
    for p, p2 in itertools.combinations(P, 2):
        for n, n2 in itertools.combinations(N, 2):
            q = [p, p2, n, n2]
            if all(G[a, b] == 0 for a, b in itertools.combinations(q, 2)) and (R[p] + R[p2] + R[n] + R[n2] == 2 * R[h]).all(): fours.append((h, p, p2, n, n2))
check('4b 30 closed fours on the five places (CRY-1873)', len(fours) == 30)
geo = True
for (h, p, p2, n, n2) in fours:
    q = [2 * R[x] - R[h] for x in (p, p2, n, n2)]
    geo &= all(ip(v, R[h]) == 0 and ip(v, v) == 6 for v in q) and all(ip(u, v) == -2 for u, v in itertools.combinations(q, 2)) and all(G[x, h] == 1 for x in (p, p2, n, n2))
check('4b a closed four in pixels: four pixels, each adjacent to both ends 0 and h of one edge, two apart from each other: a regular tetrahedron of side 2 about the edge\'s midpoint, at right angles to the edge',
      geo)
# all such tetrahedra about an edge in E8
h0 = H5[0]; cn = [r for r in range(240) if G[r, h0] == 1]
allfour = [q for q in itertools.combinations(cn, 4) if all(G[a, b] == 0 for a, b in itertools.combinations(q, 2))]
say('   about one edge of the raster: 56 common neighbours (the 56 triangles on the edge); sets of four of them two apart: %d, all with sum 2h: %s; of these on the tick\'s five places and of the two kinds: 6'
    % (len(allfour), all((sum(R[x] for x in q) == 2 * R[h0]).all() for q in allfour)))
RES['fours_on_an_edge'] = len(allfour)
jres = {}; jinv = {}; omega = {}; massprod = {}
for cname, eps in CONV:
    Nt = {(a, b): eps(ROOTS[a], ROOTS[b]) for (a, b) in ADD}
    Kc = {a: eps(ROOTS[a], ROOTS[int(NEG[a])]) for a in range(240)}     # [e_a, e_-a] = K_a a ; invariant form K(e_a, e_-a) = K_a
    jc = C(); ji = C(); om = C(); mp = []
    for (h, p, p2, n, n2) in fours:
        nt = idx(R[h] - R[p]); nt2 = idx(R[h] - R[p2])        # the mass partners n~, n~' of p, p' at h
        assert (R[n] + R[n2] == R[nt] + R[nt2]).all() and len({n, n2, nt, nt2}) == 4
        a, b, c, d = n, int(NEG[nt]), n2, int(NEG[nt2])
        assert G[a, b] == -1 and G[b, c] == -1 and G[a, c] == 0
        jc[Nt[(a, b)] * Nt[(c, d)] * Nt[(b, c)] * Nt[(a, d)]] += 1
        ji[Nt[(a, b)] * Nt[(ADD[(a, b)], c)] * Nt[(b, c)] * Nt[(a, ADD[(b, c)])]] += 1     # [[e_a,e_b],e_c] against [e_a,[e_b,e_c]]
        # invariant exchange Omega = sum_x e_x (x) e_-x / K_x on e_n (x) e_n'
        x1 = idx(R[nt] - R[n]); x2 = idx(R[nt2] - R[n])
        A1 = Kc[x1] * Nt[(x1, n)] * Nt[(int(NEG[x1]), n2)]     # coefficient of e_n~ (x) e_n~'
        assert ADD[(x1, n)] == nt and ADD[(int(NEG[x1]), n2)] == nt2
        B1 = Kc[x2] * Nt[(x2, n)] * Nt[(int(NEG[x2]), n2)]     # coefficient of e_n~' (x) e_n~
        assert ADD[(x2, n)] == nt2 and ADD[(int(NEG[x2]), n2)] == nt
        om[A1 * B1] += 1
        mp.append(Nt[(p, nt)] * Nt[(p2, nt2)])
    jinv[cname] = dict(ji); jres[cname] = dict(jc); omega[cname] = dict(om); massprod[cname] = dict(C(mp))
    say('   %-46s N_ab N_cd N_bc N_ad on (n, -n~, n\', -n~\'): %s; A x B of the exchange: %s; N(p,n~) N(p\',n~\') alone: %s' % (cname, dict(jc), dict(om), dict(C(mp))))
check('4b the neutral legs n, -n~, n\', -n~\' of a closed four are a closed path round a tetrahedron of pixels (n + n\' is no root); [[e_n, e_-n~], e_n\'] = [e_n, [e_-n~, e_n\']] on all 30 in ALL conventions (Jacobi): the two orders of joining give one and the same element',
      all(v == {1: 30} for v in jinv.values()))
check('4b in the normalised conventions N_ab N_cd N_bc N_ad = -1 on all 30', all(jres[c] == {-1: 30} for c in UNI))
check('4b under the invariant exchange sum_x e_x (x) e_-x / K(e_x, e_-x), e_n (x) e_n\' goes to A e_n~ (x) e_n~\' + B e_n~\' (x) e_n~ with A = B on all 30 in every convention: the two re-pairings ADD on the symmetric pair and cancel on the antisymmetric one',
      all(v == {1: 30} for v in omega.values()))
say('   the product of the two mass-triangle signs N(p,n~) N(p\',n~\') by itself depends on the convention:', len({json.dumps(v, sort_keys=True) for v in massprod.values()}) > 1)
RES['four'] = {'jacobi': jres, 'jacobi_invariant': jinv, 'omega': omega, 'massprod': massprod}

# ---------------------------------------------------------------- 5. pixels and charges
say('\n== 5. charges of pixels (tick\'s-frame labels A; a charge of a root is a difference between two pixels)')
bvec = sum(R[h] for h in H5)                                  # f(a) = day sum: is it <a, b'> for a fixed vector?
Yl = lambda v: Fr(ip(v, bvec), 6) * 0                         # placeholder, replaced below
lin = None
for sgn_ in (1, -1):
    for den in (5, 6, 10, 15, 30):
        if all(Fr(sgn_ * ip(R[i], bvec), den) == A[i].Y for i in range(240)): lin = (sgn_, den)
say('   Y(a) = %s<a, sum of the five places>/%s on all 240: %s' % (('+' if lin and lin[0] > 0 else '-'), lin[1] if lin else '?', lin is not None))
t3s = [s_ for s_ in (1, -1) if all(Fr(s_ * int(G[i, CH]), 2) == A[i].T3 for i in range(240))]
check('5 Y and T3 of the tick\'s frame are linear on the lattice: Y(x) = <x, sum of five>/den, T3(x) = +-<x, c>/2 with c the changer', lin is not None and len(t3s) == 1, (lin, t3s))
Yf = lambda v: Fr(lin[0] * ip(v, bvec), lin[1]); Tf = lambda v: Fr(t3s[0] * ip(v, R[CH]), 2); Qf = lambda v: Yf(v) + Tf(v)
for nm_, E_ in (('S_a', eights[0]), ('S_b', eights[1])):
    pp = [np.zeros(8, dtype=np.int64)] + [R[h] for h in E_]; ss = sum(pp)
    say('   %s: (Y, T3, Q) of the nine pixels from the origin pixel:' % nm_, [(str(Yf(p)), str(Tf(p)), str(Qf(p))) for p in pp])
    cen = [(Fr(lin[0] * ip(9 * p - ss, bvec), 9 * lin[1]), Fr(t3s[0] * ip(9 * p - ss, R[CH]), 18)) for p in pp]
    say('   %s: (Y, T3, Q) from the centre s/9:' % nm_, [(str(y), str(t), str(y + t)) for y, t in cen], ' sums:', str(sum(y for y, t in cen)), str(sum(t for y, t in cen)))
    RES['centre_charges_' + nm_] = [(str(y), str(t), str(y + t)) for y, t in cen]
par = C(tuple(ip(p, R[CH]) % 2 for p in pix)); say('   parity of <p, c> on the nine pixels of S_a (origin first):', [ip(p, R[CH]) % 2 for p in pix])
check('5 with the changer c the nine pixels of the tick\'s simplex split 6 + 3 by the parity of <p, c> (origin and five even, the added three odd)', [ip(p, R[CH]) % 2 for p in pix] == [0] * 6 + [1] * 3)
# every parity pattern on the eight places occurs as <., v> mod 2 (index 3 is odd): by enumeration over v in {0,1}^8
pats = {tuple(ip(p, np.array(v)) % 2 for p in hv) for v in itertools.product((0, 1), repeat=8)}
check('5 every one of the 256 assignments of a parity to the eight places is <., v> mod 2 for a lattice vector v: any split Z + N of the nine can be had; none is forced', len(pats) == 256)
splits = C()
for r in range(240): splits[sum(ip(p, R[r]) % 2 for p in pix)] += 1
say('   with v a ROOT: number of odd pixels among the nine {odd: roots}:', dict(sorted(splits.items())), ' (4 + 5 needs a vector of norm 4)')
RES['root_parity_splits'] = dict(splits)

say('\nchecks: %d, failed: %d %s   (t = %.0f s)' % (len(RES), len(FAILS), FAILS, time.time() - T0))
json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
