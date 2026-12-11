"""run2165: does the structure give a net of twelve neighbours in three directions of space?
1 the 240 steps of the raster projected to space (two frames on file); 2 A3 subsystems under the tick and under c;
3 the net of closed-four steps; 4 saturation as exact counts.  Exact integers / Fractions.
Run: PYTHONPATH=. .venv/bin/python sims/run2165/run.py > sims/run2165/out.txt
"""
import sys, os, json, itertools, collections, time
from fractions import Fraction as Fr
from math import gcd
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
import numpy as np
import sympy as sp
from physics import e8, tick

C = collections.Counter
RES = {}; FAILS = []; NOTES = {}
def check(key, cond, detail=''):
    print(('OK   ' if cond else 'FAIL ') + key + ((' | ' + str(detail)) if detail != '' else ''), flush=True)
    RES[key] = {'ok': bool(cond), 'detail': str(detail)}
    if not cond: FAILS.append(key)
def note(key, val):
    print('NOTE ' + key + ' | ' + str(val), flush=True); NOTES[key] = str(val)
def say(*a): print(*a, flush=True)

R = np.array(e8.ROOTS, dtype=np.int64); CA = np.array(e8.CARTAN, dtype=np.int64)
G = R @ CA @ R.T
ROOTS = [tuple(int(x) for x in r) for r in R]
IDX = {r: i for i, r in enumerate(ROOTS)}
idx = lambda v: IDX.get(tuple(int(t) for t in v), -1)
ip = lambda u, v: int(np.asarray(u) @ CA @ np.asarray(v))
NEG = np.array([idx(-R[i]) for i in range(240)])
THETA = np.array(e8.THETA, dtype=np.int64)
CAs = sp.Matrix(CA.tolist())
I8 = sp.eye(8)

def setup(order):
    WT = np.array(tick.tick_matrix(order), dtype=np.int64)
    cT = np.array(e8.word([k for k in order if k != 0]), dtype=np.int64)
    W = np.array([idx(WT @ R[i]) for i in range(240)]); Cx = np.array([idx(cT @ R[i]) for i in range(240)])
    return WT, cT, W, Cx
WT, CT, W, CX = setup(tick.STANDARD_ORDER)
def orbit(r, perm=None):
    perm = W if perm is None else perm
    o = [int(r)]
    while perm[o[-1]] != r: o.append(int(perm[o[-1]]))
    return o
F = np.array([tick.day_sum(ROOTS[i]) for i in range(240)])

# ------------------------------------------------------------- 0. the tick's objects (as runs 2161, 2163)
cyc5 = [r for r in range(240) if len(orbit(r)) == 5 and F[r] == -6 and all(G[r, s] == 1 for s in orbit(r)[1:])]
H5 = orbit(min(cyc5)); assert set(cyc5) == set(H5)
J = [r for r in range(240) if all(G[r, h] == 1 for h in H5)]
eights = [H5 + list(T) for T in itertools.combinations(J, 3) if all(G[a, b] == 1 for a, b in itertools.combinations(T, 2))]
assert len(eights) == 2 and {int(W[h]) for h in eights[0]} == set(eights[1])
f3 = [r for r in range(240) if sorted(int(v) for v in G[r, H5]) == [0, 0, 1, 1, 1]]
def EO(r):
    s, e, o = r, 0, 0
    for t in range(30):
        s = W[s]; bb = int(R[s] @ CA @ THETA)
        if t % 2 == 0: e += bb
        else: o += bb
    return (e, o)
P = [r for r in f3 if EO(r) == (-9, 6)]; N = [r for r in f3 if EO(r) == (6, -9)]
assert len(P) == 10 and len(N) == 10
fours = [(p, p2, n, n2) for p, p2 in itertools.combinations(P, 2) for n, n2 in itertools.combinations(N, 2)
         if all(G[a, b] == 0 for a, b in itertools.combinations((p, p2, n, n2), 2))]
assert len(fours) == 30
MOV5 = [idx(R[a] - R[b]) for a in H5 for b in H5 if a != b]
ADD3a, ADD3b = eights[0][5:], eights[1][5:]

# ------------------------------------------------------------- projectors of the tick (exact)
Ws = sp.Matrix(WT.tolist())
pw = [I8]
for k in range(1, 30): pw.append(pw[-1] * Ws)
assert pw[29] * Ws == I8
P1 = sum(pw, sp.zeros(8)) / 30
P2 = sum(((-1) ** k * pw[k] for k in range(30)), sp.zeros(8)) / 30
P3 = sum(((2 if k % 3 == 0 else -1) * pw[k] for k in range(30)), sp.zeros(8)) / 30
P5 = I8 - P1 - P2 - P3
PV = P1 + P2 + P3
assert [M.rank() for M in (P1, P2, P3, P5)] == [1, 1, 2, 4] and all(M * M == M for M in (P1, P2, P3, P5))
sip = lambda x, y: (x.T * CAs * y)[0, 0]
col = lambda v: sp.Matrix([int(t) for t in v])
b = -sum((col(R[h]) for h in H5), sp.zeros(8, 1))
assert Ws * b == b and sip(b, b) == 30
u2c = [r for r in range(240) if W[r] == NEG[r]]; assert len(u2c) == 2
Rc = [col(R[i]) for i in range(240)]
VI = [PV * Rc[i] for i in range(240)]                         # images in V4
sig = lambda x: sip(x, col(R[U2]))
def five_weights(U2):
    u2 = col(R[U2])
    cands = {}
    for i in range(240):
        v = VI[i]
        if sip(v, v) == Fr(4, 5) and sip(v, b) in (2, -3): cands[tuple(v)] = v
    assert len(cands) == 5
    three = [v for v in cands.values() if sip(v, b) == 2]; two = [v for v in cands.values() if sip(v, b) == -3]
    c1 = three[0]; c2 = Ws * c1; c3 = Ws * c2
    assert Ws * c3 == c1 and {tuple(c1), tuple(c2), tuple(c3)} == {tuple(v) for v in three}
    c4 = [v for v in two if sip(v, u2) == 1][0]; c5 = [v for v in two if sip(v, u2) == -1][0]
    return u2, [c1, c2, c3, c4, c5]
U2 = u2c[0]
u2, cf = five_weights(U2)
q5 = lambda x, y: -5 * sip(P1 * x, y) + 3 * sip(P2 * x, y) + sip(P3 * x, y)
links = cf[:3] + [-cf[3]]
GM = sp.Matrix(4, 4, lambda i, j: q5(links[i], links[j]))
check('0 the still five: c1+..+c5 = 0, b = 5(c1+c2+c3), u2 = c4 - c5, all five null for q5, and c1, c2, c3, -c4 have the links\' Gram (0, -1) [CRY-1836 re-derived from physics]',
      sum(cf, sp.zeros(8, 1)) == sp.zeros(8, 1) and 5 * (cf[0] + cf[1] + cf[2]) == b and cf[3] - cf[4] == u2 and all(q5(c, c) == 0 for c in cf) and GM == sp.eye(4) - sp.ones(4, 4))
Bm = sp.Matrix.hstack(*links)
Binv = (Bm.T * CAs * Bm).inv() * Bm.T * CAs
MC = [tuple(Binv * VI[i]) for i in range(240)]               # coordinates a_i of the image in the links n_1..n_4
check('0 Phi_5: every root\'s image in V4 is a WHOLE combination of the four links, and the images generate all of M', all(all(x.q == 1 for x in a) for a in MC)
      and all(tuple(sp.Integer(int(i == j)) for j in range(4)) in set(MC) for i in range(4)))
MC = [tuple(int(x) for x in a) for a in MC]
tauM = (1, 1, 1, 1)
tau = sum(links, sp.zeros(8, 1))
note('0 tau = n1+n2+n3+n4 as a vector of V4 (b, u2 parts): <tau,b>/30, <tau,u2>/2, q5(tau)', (sip(tau, b) / 30, sip(tau, u2) / 2, q5(tau, tau)))
note('0 the tick on the links (g_5): images of n1..n4 in link coordinates; is tau kept', ([tuple(int(x) for x in Binv * (Ws * l)) for l in links], Ws * tau == tau))

# ============================================================= PART 1: the 240 steps projected to space
say('\n== 1. the 240 steps projected to space')
classes = C()
for i in range(240):
    classes[('moving A4' if i in MOV5 else 'still A4' if VI[i] == Rc[i] else 'other', sip(VI[i], VI[i]))] += 1
note('1 the 240 by their part in V4 (kind, squared length of the part)', dict(classes))
check('1 exactly 20 roots have NO part in V4 (b, u2, thirds): the movers among the five places (the moving A4); 20 lie wholly in V4 (the still A4)',
      sum(1 for i in range(240) if VI[i] == sp.zeros(8, 1)) == 20 and all(VI[i] == sp.zeros(8, 1) for i in MOV5) and sum(1 for i in range(240) if VI[i] == Rc[i]) == 20)
# ---- frame (T): Phi_5, time = tau; space in cube coordinates, s_j = (1/2)(+-1,+-1,+-1)
S2 = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]])     # 2 s_j
spT = [tuple(int(x) for x in (np.array(a) @ S2)) for a in MC]            # 2 x place
okn = all(Fr(sum(x * x for x in spT[i]), 4) == q5(VI[i], VI[i]) + q5(VI[i], tau) ** 2 / 12 for i in range(240))
check('1T place = sum a_j s_j is the part perpendicular to tau for q5: |place|^2 = q5(v) + q5(v,tau)^2/12 (240 of 240)', okn)
imT = C(spT)
byn = collections.defaultdict(lambda: [0, 0])
for v, m in imT.items():
    byn[Fr(sum(x * x for x in v), 4)][0] += 1; byn[Fr(sum(x * x for x in v), 4)][1] += m
note('1T distinct space steps', len(imT))
note('1T squared length -> (distinct steps, roots)', {str(k): tuple(v) for k, v in sorted(byn.items())})
note('1T roots at one place in space (image 0)', imT[(0, 0, 0)])
zeroT = [i for i in range(240) if spT[i] == (0, 0, 0)]
note('1T which: movers of the five / others (link coordinates of the others)', (sum(1 for i in zeroT if i in MOV5), sorted(C(MC[i] for i in zeroT if i not in MOV5).items())))
bcc = lambda v: len({x % 2 for x in v}) == 1                              # 2 x place all even or all odd
fccv = lambda v: all(x % 2 == 0 for x in v) and (sum(v) // 2) % 2 == 0
allT = set(imT)
gens_ok = all(bcc(v) for v in allT) and all(tuple(s) in allT for s in S2.tolist())
check('1T the image is the BODY-CENTRED lattice (A3*): every image has 2 x place all even or all odd, and the four s_j are images', gens_ok)
eight = [tuple(sg * x for x in s) for s in S2.tolist() for sg in (1, -1)]
note('1T the eight nearest steps +-s_j: roots on each', {str(v): imT.get(v, 0) for v in eight})
twelve = [tuple(int(x) for x in (S2[i] - S2[j])) for i in range(4) for j in range(4) if i != j]
note('1T the twelve face-centred steps s_i - s_j: roots on each', {str(v): imT.get(v, 0) for v in twelve})
six = [tuple(int(x) for x in sg * (S2[i] + S2[j])) for i in range(4) for j in range(i + 1, 4) for sg in (1,)]
note('1T the six cube-axis steps s_i + s_j: roots on each', {str(v): imT.get(v, 0) for v in six})
check('1T all twelve face-centred steps are images of roots, but unequally and among other steps', all(imT.get(v, 0) > 0 for v in twelve), sorted(C(imT.get(v, 0) for v in twelve).items()))
note('1T images of the still five c1..c5 (2 x place)', [tuple(int(x) for x in (np.array([int(y) for y in Binv * c]) @ S2)) for c in cf])
sym = lambda v: tuple(sorted(abs(x) for x in v))
note('1T image set closed under the cube\'s 48 symmetries?', all(tuple(s * v[p] for s, p in zip(sg, pm)) in allT for v in allT for pm in itertools.permutations(range(3)) for sg in itertools.product((1, -1), repeat=3)))
note('1T steps by shape |2 x place| sorted -> distinct steps', dict(sorted(C(sym(v) for v in allT).items())))
# ---- frame (B): time = b; space = u2 + thirds
u2idx = U2
spB = [(sip(Rc[i], u2), tuple(P3 * Rc[i])) for i in range(240)]
imB = C(spB)
zeroB = [i for i in range(240) if spB[i][0] == 0 and all(x == 0 for x in spB[i][1])]
check('1B thirty roots stay at one place in space when time is b: the 20 movers of the five and the five places with their opposites',
      len(zeroB) == 30 and set(zeroB) == set(MOV5) | set(H5) | {int(NEG[h]) for h in H5})
prof = C((int(spB[i][0]), sip(P3 * Rc[i], P3 * Rc[i])) for i in range(240))
note('1B distinct space steps', len(imB))
note('1B (sigma = <a,u2>, |a_3|^2) -> roots', {str(k): v for k, v in sorted(prof.items())})
planeset = {v[1] for v in imB}
note('1B distinct parts in the plane of thirds, by squared length', dict(sorted(C(str(sip(sp.Matrix(v), sp.Matrix(v))) for v in planeset).items())))
wk = [P3 * c for c in cf[:3]]
lat_ok = True
A2s = sp.Matrix.hstack(wk[0], wk[1]); A2inv = (A2s.T * CAs * A2s).inv() * A2s.T * CAs
for i in range(240):
    co = A2inv * (P3 * Rc[i]); lat_ok &= all(x.q == 1 for x in co)
check('1B the image is a hexagonal prism lattice: (whole combinations of the three w_k, sum zero, |w_k|^2 = 2/3: A2*) + (whole multiples of u2/2), an orthogonal sum; parts occur independently',
      lat_ok and sip(wk[0], wk[0]) == Fr(2, 3) and sip(wk[0], wk[1]) == Fr(-1, 3) and {int(v[0]) for v in imB} == {-2, -1, 0, 1, 2}
      and any(v[0] == 1 and all(x == 0 for x in v[1]) for v in imB) and any(v[0] == 0 and sp.Matrix(v[1]) in (wk[0], -wk[0], wk[1], -wk[1], wk[2], -wk[2]) for v in imB))
def normsB(c2, c3):
    d = collections.defaultdict(lambda: [0, 0])
    for v, m in imB.items():
        if v[0] == 0 and all(x == 0 for x in v[1]): continue
        nn = c2 * Fr(int(v[0]) ** 2, 2) + c3 * sip(sp.Matrix(v[1]), sp.Matrix(v[1]))
        d[nn][0] += 1; d[nn][1] += m
    return {str(k): tuple(v) for k, v in sorted(d.items())[:4]}
for nm, (c2, c3) in {'q5 (3, 1)': (3, 1), 'Phi_Z (1, 1)': (1, 1), 'Phi_tau (1/6, 1)': (Fr(1, 6), 1), 'day map D4 (225, 100)': (225, 100)}.items():
    note('1B form %s: the four shortest squared lengths -> (distinct steps, roots)' % nm, normsB(c2, c3))
note('1B a face-centred lattice sits inside the prism iff c2/c3 = 8/(3 m^2), a body-centred one iff c2/c3 = 1/(6 m^2) (by hand: layers along the cube diagonal)',
     {'q5': '3: neither', 'Phi_Z': '1: neither', 'Phi_tau': '1/6: both (m = 4, m = 1)', 'D4': '9/4: neither'})
# Phi_tau form: the face-centred twelve inside the prism: six A2 roots in the plane and +-(w + 2 u2); axial part of a root is at most u2
A2roots = [v for v in imB if v[0] == 0 and sip(sp.Matrix(v[1]), sp.Matrix(v[1])) == 2]
check('1B with Phi_tau\'s form the face-centred twelve would be the six A2 steps in the plane (images of roots: %d) and six steps w +- 2 u2, which are NOT images of any root (a root\'s part along u2 is at most u2)' % len(A2roots),
      len(A2roots) == 6 and max(abs(int(v[0])) for v in imB) == 2 and not any(abs(int(v[0])) == 4 for v in imB))
c2s, c3s = sp.symbols('c2 c3', positive=True)
apex = c2s / 2 + c3s * sip(wk[0], wk[0]); side = c3s * sip(wk[0] - wk[1], wk[0] - wk[1])
note('1B the nine pixels of S_a in space when time is b: six at one point (the origin and the five places) and the three added places at u2/2 - w_k: squared distances apex-to-added, added-to-added; regular tetrahedron iff c2/c3 =', (apex, side, sp.solve(sp.Eq(apex, side), c2s)[0] / c3s))
st12 = [v for v in imB if abs(int(v[0])) == 1 and sip(sp.Matrix(v[1]), sp.Matrix(v[1])) == Fr(2, 3)]
note('1B at c2/c3 = 8/3 (m = 1; NOT a form on file, q5 has 3) the face-centred twelve would be the six A2 steps (1 root each) and six of the twelve steps +-u2/2 +- w_k (all twelve are images, roots on each:)', (len(st12), sorted(C(imB[v] for v in st12).items()), 'and they would not be the nearest: with c2 = 8, c3 = 3: a step w_k has 2 and a step u2/2 has 4, against 6'))
# the tick on space (B): -1 on u2, a third on the plane: order 6
note('1B the tick on space when time is b: -1 along u2 and a third of a turn in the plane (a turn by a sixth with a mirror); it permutes the image steps', all(((-v[0]), tuple(Ws * sp.Matrix(v[1]))) in imB for v in imB))
# ---- scan of time axes in M: which give twelve
say('   scan: time axes t in M (whole coefficients |t_i| <= 3, primitive, time-like), the lattice M projected along t')
GMn = np.array(GM.tolist(), dtype=np.int64)
Abox = np.array(list(itertools.product(range(-7, 8), repeat=4)), dtype=np.int64)
qA = np.einsum('ij,jk,ik->i', Abox, GMn, Abox)
kiss = C(); twl = []; egt = []
g5m = np.array([[int(x) for x in Binv * (Ws * l)] for l in links], dtype=np.int64).T    # columns = images of links
for t in itertools.product(range(-3, 4), repeat=4):
    if t == (0, 0, 0, 0) or gcd(gcd(abs(t[0]), abs(t[1])), gcd(abs(t[2]), abs(t[3]))) != 1: continue
    if next(x for x in t if x != 0) < 0: continue
    tv = np.array(t, dtype=np.int64); Nn = -int(tv @ GMn @ tv)
    if Nn <= 0: continue
    qat = Abox @ GMn @ tv
    val = Nn * qA + qat * qat
    keys = Nn * (Abox @ GMn) + np.outer(qat, GMn @ tv)
    nz = val > 0
    mn = val[nz].min()
    k = len({tuple(r) for r in keys[nz & (val == mn)].tolist()})
    kiss[k] += 1
    fixed = bool((g5m @ tv == tv).all())
    if k == 12: twl.append((t, Nn, str(Fr(int(mn), Nn)), fixed))
    if k == 8: egt.append((t, Nn, str(Fr(int(mn), Nn)), fixed))
note('1 scan: number of nearest neighbours of M projected along t -> how many axes t (of %d)' % sum(kiss.values()), dict(sorted(kiss.items())))
note('1 scan: axes giving TWELVE (t, -q(t), nearest squared length, kept by the tick g_5)', twl[:12] + (['... %d in all' % len(twl)] if len(twl) > 12 else []))
note('1 scan: axes giving EIGHT', egt[:8] + (['... %d in all' % len(egt)] if len(egt) > 8 else []))
tfix = sp.Matrix(g5m.tolist())
note('1 scan: the tick\'s fixed axis in M (kernel of g_5 - 1) and its nearest-neighbour number', ([tuple(v) for v in (tfix - sp.eye(4)).nullspace()],))

# ============================================================= PART 2: A3 inside E8
say('\n== 2. A3 subsystems')
A3 = set()
for a in range(240):
    for bq in np.nonzero(G[a] == -1)[0]:
        ab = idx(R[a] + R[bq])
        for c in np.nonzero((G[bq] == -1) & (G[a] == 0))[0]:
            bc = idx(R[bq] + R[c]); abc = idx(R[ab] + R[c])
            s = [a, int(bq), int(c), ab, bc, abc]
            A3.add(frozenset(s + [int(NEG[x]) for x in s]))
check('2 E8 has 7560 subsystems of type A3 (twelve roots each)', len(A3) == 7560 and all(len(s) == 12 for s in A3), len(A3))
def orbit_hist(perm):
    seen = set(); h = C(); short = []
    for s in A3:
        if s in seen: continue
        o = [s]; x = frozenset(int(perm[r]) for r in s)
        while x != s: o.append(x); x = frozenset(int(perm[r]) for r in x)
        seen.update(o); h[len(o)] += 1
        if len(o) <= 6: short.append(o)
    return h, short
hW, shortW = orbit_hist(W); hC, shortC = orbit_hist(CX)
note('2 orbits of the 7560 under the tick W: length -> number of orbits', dict(sorted(hW.items())))
note('2 orbits of the 7560 under c (eight reflections): length -> number of orbits', dict(sorted(hC.items())))
check('2 NO A3 is kept by the tick, and none by c', 1 not in hW and 1 not in hC)
STILL = frozenset(i for i in range(240) if VI[i] == Rc[i]); MOVS = frozenset(MOV5)
def describe(s):
    d = []
    if s <= STILL: d.append('inside the still A4')
    if s <= MOVS: d.append('inside the moving A4 (four of the five places)')
    d.append('rank of part in V4 = %d' % sp.Matrix.hstack(*[VI[i] for i in s]).rank())
    d.append('parts: b %s, u2 %s, thirds %s, fifths %s' % tuple(sp.Matrix.hstack(*[Pq * Rc[i] for i in s]).rank() for Pq in (P1, P2, P3, P5)))
    return '; '.join(d)
for o in sorted(shortW, key=len):
    note('2 short orbit under W, length %d' % len(o), describe(o[0]))
for o in sorted(shortC, key=len):
    note('2 short orbit under c, length %d' % len(o), 'rank parts: ' + describe(o[0]))
# kept by a power W^k
def wpow(k):
    p = np.arange(240)
    for _ in range(k): p = W[p]
    return p
keptk = {}
for k in (2, 3, 5, 6, 10, 15):
    p = wpow(k); keptk[k] = sum(1 for s in A3 if frozenset(int(p[r]) for r in s) == s)
note('2 A3 kept by W^k: k -> number', keptk)
W2 = wpow(2)
kept2 = [s for s in A3 if frozenset(int(W2[r]) for r in s) == s]
note('2 the A3 kept by W^2', [describe(s) for s in kept2])
# the A3 of four of the still five
def a3_of(ws):
    s = set()
    for x in ws:
        for y in ws:
            if x is not y:
                v = x - y; i = [j for j in range(240) if Rc[j] == v]; assert len(i) == 1; s.add(i[0])
    return frozenset(s)
A3_4 = a3_of(cf[:4]); A3_5 = a3_of(cf[:3] + [cf[4]])
ok2 = A3_4 in A3 and A3_5 in A3 and frozenset(int(W[r]) for r in A3_4) == A3_5 and frozenset(int(W2[r]) for r in A3_4) == A3_4
check('2 the A3 on c1, c2, c3, c4 (twelve roots c_i - c_j) and the one on c1, c2, c3, c5 are exchanged by the tick and each kept by two ticks, which turn it by a third (cycle c1 -> c3 -> c2, the fourth fixed)', ok2)
check('2 these two are the ONLY A3 kept by W^2', set(kept2) == {A3_4, A3_5}, len(kept2))
# its twelve roots in link coordinates and for q5
lk = sorted(C((MC[i], int(q5(Rc[i], Rc[i]))) for i in A3_4).items())
note('2 the A3 on c1..c4 in link coordinates (n1..n4) with q5-length: n_i - n_j has +2, +-(n_k + n_4) has -2', lk)
spanq = sp.Matrix.hstack(*[Rc[i] for i in A3_4])
bas = spanq.columnspace()
Gq = sp.Matrix(3, 3, lambda i, j: q5(bas[i], bas[j]))
note('2 q5 on that A3\'s three-space: determinant of its Gram, and it holds vectors of q5-length +2 and -2: signature (2, 1), not space', (Gq.det(),))
note('2 E12\'s own twelve, n_i - n_j for all four links: the six with n_4 are +-(c_k + c_4): images of how many roots each; are they roots', (sorted(C(sum(1 for i in range(240) if MC[i] == tuple(int(x) for x in (np.eye(4, dtype=int)[k] - np.eye(4, dtype=int)[3]))) for k in range(3)).items()), 'not roots: |c_k + c_4|^2 = %s' % sip(cf[0] + cf[3], cf[0] + cf[3])))
# rank-3 systems the tick does keep: roots in its three-dimensional invariant spaces
r_bt = [i for i in range(240) if (P2 + P5) * Rc[i] == sp.zeros(8, 1)]; r_ut = [i for i in range(240) if (P1 + P5) * Rc[i] == sp.zeros(8, 1)]
def typ(rs):
    rs = list(rs); n = len(rs)
    comp = []; left = set(rs)
    while left:
        x = left.pop(); cmpn = {x}; fr = [x]
        while fr:
            y = fr.pop()
            for z in list(left):
                if G[y, z] != 0: left.discard(z); cmpn.add(z); fr.append(z)
        comp.append(len(cmpn))
    return sorted(comp)
note('2 roots in the tick\'s two invariant three-spaces: b + thirds -> components by size; u2 + thirds -> components', (typ(r_bt), typ(r_ut)))
check('2 the only rank-three root system the tick keeps is A2 + A1 (six roots in the plane of thirds and +-u2): eight neighbours, not twelve; b + thirds holds the same A2 only', typ(r_ut) == [2, 6] and typ(r_bt) == [6])
# candidates named in the task
def a3_inside(rs): rs = frozenset(rs); return sum(1 for s in A3 if s <= rs)
pl8a = [idx(R[a] - R[bq]) for a in eights[0] for bq in eights[0] if a != bq]
tw_pix = sorted({tuple(int(t) for t in p) for p in [np.zeros(8, dtype=np.int64)] + [R[h] for h in eights[0]] + [R[h] for h in eights[1]]})
tw_roots = {idx(np.array(p) - np.array(q)) for p in tw_pix for q in tw_pix if p != q} - {-1}
deg12 = sorted(sum(1 for q in tw_pix if q != p and idx(np.array(p) - np.array(q)) >= 0) for p in tw_pix)
note('2 the tick\'s twelve pixels (S_a with S_b): neighbours of each within the twelve; roots among their differences; A3 inside those roots', (deg12, len(tw_roots), a3_inside(tw_roots)))
note('2 A3 inside: the moving A4 (five places) / the still A4 / the movers of the eight places (A7) / the three added places\' movers', (a3_inside(MOV5), a3_inside(STILL), a3_inside(pl8a), typ([idx(R[a] - R[bq]) for a in ADD3a for bq in ADD3a if a != bq])))
A3mov = [s for s in A3 if s <= MOVS]
note('2 the five A3 of four places: orbit under W, kept by W^5', (len({frozenset(int(W[r]) for r in s) for s in A3mov} & set(A3mov)), all(frozenset(int(wpow(5)[r]) for r in s) == s for s in A3mov)))
# literal order
WTl, CTl, Wl, CXl = setup(tick.LITERAL_ORDER)
def hist_for(perm):
    seen = set(); h = C()
    for s in A3:
        if s in seen: continue
        o = [s]; x = frozenset(int(perm[r]) for r in s)
        while x != s: o.append(x); x = frozenset(int(perm[r]) for r in x)
        seen.update(o); h[len(o)] += 1
    return h
check('2 literal order of the reflections: the same orbit lengths, for W and for c', hist_for(Wl) == hW and hist_for(CXl) == hC)

# ============================================================= PART 3: the coarse layer, closed fours
say('\n== 3. closed fours as coarse steps')
place_of = {}
for f in fours:
    s4 = sum(R[x] for x in f); h = idx(s4 // 2); assert h in H5 and all(int(t) % 2 == 0 for t in s4); place_of[f] = h
check('3 with the tick\'s kinds the 30 closed fours give exactly five coarse steps 2h_k (six fours each); with opposites ten', sorted(C(place_of.values()).values()) == [6] * 5)
steps10 = [2 * R[h] for h in H5] + [-2 * R[h] for h in H5]
adj = sum(1 for x, y in itertools.combinations(steps10, 2) if any((x - y == s).all() for s in steps10))
note('3 net of the ten steps +-2h_k: dimension spanned; pairs of neighbours of a coarse pixel that are neighbours of each other', (int(np.linalg.matrix_rank(np.array(steps10))), adj))
note('3 Gram of the five places (2 on the diagonal, 1 off: with the origin a 5-simplex); h_i - h_j is a root: with these 20 the steps are A5\'s 30', (sorted(C(int(G[a, bq]) for a in H5 for bq in H5).items()), len({idx(R[a] - R[bq]) for a in H5 for bq in H5 if a != bq} | set(H5) | {int(NEG[h]) for h in H5})))
note('3 the five places in space: frame (B) (sigma, |a_3|^2); frame (T) 2 x place', ([(int(spB[h][0]), str(sip(P3 * Rc[h], P3 * Rc[h]))) for h in H5], [spT[h] for h in H5]))
check('3 the five places have NO extension in space: one point when time is b; one and the same step when time is tau', all(i in zeroB for i in H5) and len({spT[h] for h in H5}) == 1)
note('3 the three added places (S_a; S_b) in space: frame (B) (sigma, |a_3|^2); frame (T)', ([(int(spB[h][0]), str(sip(P3 * Rc[h], P3 * Rc[h]))) for h in ADD3a + ADD3b], [spT[h] for h in ADD3a + ADD3b]))
E8a = eights[0]
note('3 the eight places (S_a): rank of their space parts, frame (B) / frame (T); distinct space positions', (sp.Matrix.hstack(*[(P2 + P3) * Rc[h] for h in E8a]).rank(), int(np.linalg.matrix_rank(np.array([spT[h] for h in E8a]))), len({spB[h] for h in E8a}), len({spT[h] for h in E8a})))
# label-free fours
def fours_about(h):
    nb = [r for r in range(240) if G[r, h] == 1]
    cnt = 0
    for a, bq in itertools.combinations(nb, 2):
        if G[a, bq] != 0: continue
        for c in nb:
            if c > bq and G[a, c] == 0 and G[bq, c] == 0:
                d = idx(2 * R[h] - R[a] - R[bq] - R[c])
                if d > c and G[d, a] == 0 and G[d, bq] == 0 and G[d, c] == 0: cnt += 1
    return cnt
fa = {h: fours_about(h) for h in (H5[0], ADD3a[0], U2, 0)}
check('3 without the kinds: about EVERY root h there are 630 fours of mutually orthogonal roots with sum 2h (tested: a place, an added place, u2, a simple root): the net of such steps is 2 E8 itself, 240 neighbours',
      set(fa.values()) == {630}, fa)
# on eight places with the tick's kinds
note('3 closed fours of the tick\'s kinds (2 of P, 2 of N) with sum 2h for h among the three added places', sum(1 for f in fours if place_of[f] in ADD3a + ADD3b))
# the four's own twelve
okA = True; spr = C(); shapesB = C(); shapesT = C()
for f in fours:
    d12 = [R[x] - R[y] for x in f for y in f if x != y]
    gr = sp.Matrix([[ip(x, y) for y in d12] for x in d12])
    okA &= gr.rank() == 3 and all(ip(x, x) == 4 for x in d12) and sorted(C(ip(d12[0], y) for y in d12).items()) == [(-4, 1), (-2, 4), (0, 2), (2, 4), (4, 1)] and all(ip(x, R[place_of[f]]) == 0 for x in d12)
    dv = [col(x) for x in d12]
    rb = sp.Matrix.hstack(*[(P2 + P3) * x for x in dv]).rank(); r1 = sp.Matrix.hstack(*[P1 * x for x in dv]).rank(); r5 = sp.Matrix.hstack(*[P5 * x for x in dv]).rank()
    shapesB[(r1, sp.Matrix.hstack(*[P2 * x for x in dv]).rank(), sp.Matrix.hstack(*[P3 * x for x in dv]).rank(), r5)] += 1
    tt = [tuple(int(t) for t in (np.array([int(y) for y in Binv * (PV * x)]) @ S2)) for x in dv]
    shapesT[(int(np.linalg.matrix_rank(np.array(tt))), tuple(sorted(C(sum(t * t for t in v) for v in tt).items())))] += 1
check('3 the four pixels of a closed four are a regular tetrahedron of side 2: their twelve differences have squared length 4 and the products of A3 doubled (an A3 scaled by sqrt2), in the three directions perpendicular to h inside the four\'s own four-space (30 of 30)', okA)
note('3 where that three-space lies: ranks of the twelve differences\' parts along (b, u2, thirds, fifths) -> fours', dict(shapesB))
note('3 the twelve differences projected to space, frame (T): (rank, {4|place|^2: count}) -> fours', dict(shapesT))
# P, N in space
note('3 the kinds in space, frame (B): (sigma, |a_3|^2) for P; for N', (sorted(C((int(spB[r][0]), str(sip(P3 * Rc[r], P3 * Rc[r]))) for r in P).items()), sorted(C((int(spB[r][0]), str(sip(P3 * Rc[r], P3 * Rc[r]))) for r in N).items())))
f0 = fours[0]
note('3 one closed four in space, frame (B): its four members (sigma, thirds part as multiples of w1, w2)', [(int(spB[r][0]), tuple(A2inv * (P3 * Rc[r]))) for r in f0])
note('3 distinct space positions of the four members, frame (B) -> fours; frame (T) -> fours', (dict(C(len({spB[r] for r in f}) for f in fours)), dict(C(len({spT[r] for r in f}) for f in fours))))

# ============================================================= PART 4: saturation
say('\n== 4. saturation as counts')
def max_clique(rs):
    rs = list(rs); best = [0]; cnt = C()
    def grow(cur, cand):
        cnt[len(cur)] += 1
        if len(cur) > best[0]: best[0] = len(cur)
        for i, x in enumerate(cand):
            grow(cur + [x], [y for y in cand[i + 1:] if G[x, y] == 1])
    grow([], rs)
    return best[0], dict(cnt)
m3, c3 = max_clique(sorted(A3_4)); m3m, c3m = max_clique(sorted(A3mov[0]))
check('4 on an A3 sub-raster (twelve neighbours): from a pixel 12 links, 24 triangles, 8 tetrahedra, and NO five mutually adjacent pixels (the same for an A3 in the still A4 and one in the moving A4)',
      m3 == 3 and c3 == c3m and c3[1] == 12 and c3[2] == 24 and c3[3] == 8 and 4 not in c3, c3)
# a fifth in E8
tets = []
s = sorted(A3_4)
for a, bq, c in itertools.combinations(s, 3):
    if G[a, bq] == 1 and G[a, c] == 1 and G[bq, c] == 1: tets.append((a, bq, c))
fifth = C(sum(1 for r in range(240) if all(G[r, x] == 1 for x in t)) for t in tets)
fifth_in = C(sum(1 for r in s if all(G[r, x] == 1 for x in t)) for t in tets)
check('4 a fifth pixel adjacent to all four of a tetrahedron: none in the A3 net, 16 in E8 for each of the eight tetrahedra (first written as 10, a slip by hand)', set(fifth_in) == {0} and set(fifth) == {16}, dict(fifth))
# chain to nine in E8 from a tetrahedron
t0 = tets[0]; cand = [r for r in range(240) if all(G[r, x] == 1 for x in t0)]
mx, _ = max_clique(cand)
check('4 in E8 the tetrahedron extends to nine mutually adjacent pixels (3 + %d more steps from the origin pixel = 8 roots, 9 pixels)' % mx, 3 + mx == 8)
for nm, rs in (('A2 + A1 (the tick\'s own rank three)', r_ut), ('moving A4 (20)', MOV5), ('still A4 (20)', sorted(STILL)), ('A5 of the five places with the origin (30)', sorted({idx(R[a] - R[bq]) for a in H5 for bq in H5 if a != bq} | set(H5) | {int(NEG[h]) for h in H5})), ('A7 movers of eight (56)', pl8a)):
    m, cc = max_clique(sorted(rs)); note('4 largest set of mutually adjacent pixels on the sub-raster %s' % nm, m + 1)
# orthogonal fours
def max_orth(rs):
    rs = list(rs); best = [0]
    def grow(cur, cand):
        if len(cur) > best[0]: best[0] = len(cur)
        for i, x in enumerate(cand):
            grow(cur + [x], [y for y in cand[i + 1:] if G[x, y] == 0 and y != NEG[x]])
    grow([], rs)
    return best[0]
check('4 a closed four (four mutually ORTHOGONAL steps) fits in no A3: at most TWO mutually orthogonal roots there (predicted three: wrong, A3 holds A1 + A1 and no more); so the closed four is not the tetrahedron of the net of twelve', max_orth(sorted(A3_4)) == 2 and max_orth(sorted(A3mov[0])) == 2 and all(max_orth(sorted(x)) == 2 for x in list(A3)[:200]))
perp4 = C(sum(1 for r in range(240) if all(G[r, x] == 0 for x in f)) for f in fours)
note('4 roots orthogonal to all four members of a closed four -> fours (the rest of its frames)', dict(perp4))
# within the four's own scaled A3: pixels at squared distance 4 from all four members inside the four's four-space
ins = C()
for f in fours:
    sub = [r for r in range(240) if sp.Matrix.hstack(*[Rc[x] for x in f] + [Rc[r]]).rank() == 4]
    ins[(len(sub), sum(1 for r in sub if all(ip(R[r] - R[x], R[r] - R[x]) == 4 for x in f)))] += 1
note('4 roots inside a closed four\'s own four-space (a D4: 24), and how many of them are two apart from all four members -> fours', dict(ins))

print('\nFAILS:', FAILS)
json.dump({'checks': RES, 'notes': NOTES, 'fails': FAILS}, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
