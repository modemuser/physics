"""Run 1849: the two E7s of E16: labels (126 roots of E8 orthogonal to theta) and space (56 steps + 70 fours of the eight links); the A7s; the map phi.
Exact (Fractions / integers / sympy). Writes only inside sims/run1849."""
import sys, json, itertools, collections, time, random
sys.dont_write_bytecode = True
sys.path.insert(0, '<local-path>')
sys.path.insert(0, '<local-path>')
from lib_batch9 import *
import lib_batch8 as ln8
import lib_hinge as lh
import numpy as np, sympy as sp
from fractions import Fraction as F
from sympy.matrices.normalforms import smith_normal_form
np.set_printoptions(linewidth=200)
RES = {}; OUT = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
T0 = time.time()
random.seed(1849)

# ------------------------------------------------------------------ 0. set-up on root indices
R = np.array(ROOTS, dtype=np.int64)                 # 240 x 8, simple-root coordinates
PR = R @ C8 @ R.T
IDX = {tuple(r): i for i, r in enumerate(ROOTS)}
th = np.array(THETA8, dtype=np.int64)
thI = IDX[tuple(THETA8)]
bvec = np.array(B_1815, dtype=np.int64)             # (3,6,8,15,10,6,3,1), <b,b> = 30
def perm_refl(i):
    new = R - PR[:, i][:, None] * R[i][None, :]
    return np.array([IDX[tuple(int(x) for x in v)] for v in new], dtype=np.int64)
PERM = [perm_refl(i) for i in range(240)]
NEG = np.array([IDX[tuple(-int(x) for x in r)] for r in R])
gth = PR[:, thI]                                    # <alpha, theta>
L = [i for i in range(240) if gth[i] == 0]
Lset = set(L)
odd = [i for i in range(240) if abs(gth[i]) == 1]
say("== 0. E7_L = roots of E8 orthogonal to theta:", len(L), "; grading <alpha,theta> counts", dict(collections.Counter(int(x) for x in gth)), "(1 + 56 + 126 + 56 + 1)")
# moving E7: the signed bit g(alpha) = <W alpha, theta>
Wp = np.array([IDX[tuple(int(x) for x in (W_MAT @ r))] for r in R])
gbit = np.array([int(ip8(W_MAT @ r, th)) for r in R])
empty_t = {i for i in range(240) if gbit[i] == 0}
Winv_L = {int(i) for i in range(240) if Wp[i] in Lset}
say("bit g(alpha) = <W alpha, theta> empty exactly on W^-1(E7_L):", empty_t == Winv_L, "; size", len(empty_t),
    "; it is the set of roots orthogonal to the vector v = W^-1 theta =", [int(x) for x in np.rint(np.linalg.inv(W_MAT.astype(float)) @ th).astype(int)])
Wm = np.eye(8, dtype=np.int64); orbit = []
v = th.copy()
for k in range(32):
    orbit.append(tuple(int(x) for x in v)); v = W_MAT @ v
say("orbit of theta under W: length", len(set(orbit)), "; -theta in the orbit:", tuple(-int(x) for x in th) in set(orbit), "; W^k theta = +-theta only for k = 0 mod 30:",
    [k for k in range(1, 31) if orbit[k % 30] in (orbit[0], tuple(-int(x) for x in th))])
say("   so the empty bit at tick t (label alpha_0 -> W^t alpha_0) is: alpha_0 orthogonal to W^-(t+1) theta: a moving E7, 30 different ones; the E7 of a given tick is the same set of roots at every tick up to the turn W (statement by definition, exact)")
RES['moving_E7'] = dict(empty_eq_Winv_E7=empty_t == Winv_L, theta_orbit=len(set(orbit)))
EMPTY_OK = empty_t == Winv_L

# ------------------------------------------------------------------ 1. A7s inside E7_L
say("\n== 1. A7 sub-root-systems of E7_L")
hr = max(L, key=lambda i: int(R[i].sum()))
unit = lambda k: IDX[tuple(int(x) for x in np.eye(8, dtype=np.int64)[k - 1])]
chain0 = [NEG[hr]] + [unit(k) for k in (1, 3, 4, 5, 6, 7)]
ok_chain = all(PR[chain0[a], chain0[b]] == (2 if a == b else (-1 if abs(a - b) == 1 else 0)) for a in range(7) for b in range(7))
say("highest root of E7 (nodes 1..7):", [int(x) for x in R[hr]], "; extended-E7 chain (-highest, a1, a3, a4, a5, a6, a7) is a chain A7:", ok_chain)
def a7_roots(chain):
    S = set()
    for i in range(7):
        s = np.zeros(8, dtype=np.int64)
        for j in range(i, 7):
            s = s + R[chain[j]]
            k = IDX[tuple(int(x) for x in s)]
            S.add(k); S.add(int(NEG[k]))
    return frozenset(S)
A0 = a7_roots(chain0)
say("   roots generated:", len(A0), "(= 56), all in E7_L:", A0 <= Lset)
orbitA = {A0}; frontier = [A0]
while frontier:
    nf = []
    for A in frontier:
        for r in L:
            B = frozenset(int(PERM[r][i]) for i in A)
            if B not in orbitA: orbitA.add(B); nf.append(B)
    frontier = nf
A7S = sorted(orbitA, key=lambda A: sorted(A))
say("W(E7)-orbit of this A7 (reflections in the 126 roots): number of A7 subsystems =", len(A7S), "(expected 36 = |W(E7)|/|W(A7) x 2| = 2903040/80640)")
# random chains: does any A7 outside the orbit occur?
found = set(); tries = 0
adj = {i: [j for j in L if PR[i, j] == -1] for i in L}
for _ in range(6000):
    ch = [random.choice(L)]
    while len(ch) < 7:
        cand = [j for j in adj[ch[-1]] if all(PR[j, k] == 0 for k in ch[:-1])]
        if not cand: break
        ch.append(random.choice(cand))
    if len(ch) == 7:
        tries += 1; found.add(a7_roots(ch))
say("random chains of 7 roots (|.|=2, consecutive -1, others 0) in E7_L:", tries, "found; distinct A7 sets among them:", len(found), "; all in the 36:", found <= set(A7S))
RES['A7_count'] = len(A7S); RES['A7_random_found'] = len(found); RES['A7_random_inside'] = found <= set(A7S)
EXH = (len(found) == 36 and found <= set(A7S))
say("   (that all A7 of E7 are one W(E7)-class is the classification, from memory; here orbit = 36 and random chains reach all 36 and none outside: sampling, not a proof of exhaustiveness)")

# per A7: simple chain, objects
wgen = np.array([random.randint(1, 10**6) for _ in range(8)], dtype=np.int64)
def simple_chain(A):
    pos = [i for i in A if int(R[i] @ wgen) > 0]
    posset = set(pos)
    simple = []
    for p in pos:
        if not any((IDX.get(tuple(int(x) for x in (R[p] - R[q])), -1) in posset) for q in pos if q != p):
            simple.append(p)
    # order along the chain
    ends = [s for s in simple if sum(1 for t in simple if PR[s, t] == -1) == 1]
    start = min(ends, key=lambda s: int(R[s] @ wgen))
    ch = [start]
    while len(ch) < 7:
        nxt = [t for t in simple if PR[ch[-1], t] == -1 and t not in ch]
        ch.append(nxt[0])
    return ch
def objects8(chain):
    """8 e_i in 8*simple-root coordinates (integers): e_1 = sum_k (8-k)/8 a_k, e_(i+1) = e_i - a_i"""
    e = [sum((8 - (k + 1)) * R[chain[k]] for k in range(7))]
    for i in range(7): e.append(e[-1] - 8 * R[chain[i]])
    return np.array(e, dtype=np.int64)      # 8 x 8, each = 8 e_i
DATA = []
for A in A7S:
    ch = simple_chain(A)
    E8i = objects8(ch)
    Gee = E8i @ C8 @ E8i.T                    # 64 <e_i, e_j>
    okG = all(Gee[i, j] == (56 if i == j else -8) for i in range(8) for j in range(8))
    okS = (E8i.sum(axis=0) == 0).all()
    C = (R @ C8 @ E8i.T)                      # 240 x 8: 8 <alpha, e_i>
    steps = {int(i) for i in A}
    st_ok = all(sorted(C[i].tolist()) == [-8, 0, 0, 0, 0, 0, 0, 8] for i in A)
    rest = [i for i in L if i not in A]
    fr_ok = all(sorted(C[i].tolist()) == [-4] * 4 + [4] * 4 for i in rest)
    od_ok = all(sorted(C[i].tolist()) in ([-2] * 6 + [6] * 2, [-6] * 2 + [2] * 6) for i in odd)
    ev_ok = all(C[i].tolist() == [0] * 8 for i in (thI, int(NEG[thI])))
    DATA.append(dict(A=A, chain=ch, E8i=E8i, C=C, okG=okG, okS=okS, st=st_ok, fr=fr_ok, od=od_ok, rest=rest, ev=ev_ok))
say("each A7: eight objects e_i (e_i.e_j = delta_ij - 1/8, sum 0): all 36 ok:", all(d['okG'] and d['okS'] for d in DATA),
    "; its 56 roots are e_i - e_j:", all(d['st'] for d in DATA), "; the other 70 roots of E7_L are the sums of four objects (+-1/2 patterns):", all(d['fr'] for d in DATA),
    "; the 112 odd roots have pairings (3/4,3/4,-1/4 x 6) or minus (a pair of objects):", all(d['od'] for d in DATA), "; theta pairs 0 with all objects:", all(d['ev'] for d in DATA))
# distinctness of the 70 fours: 70 different four-subsets
four_ok = True
for d in DATA:
    Sset = {tuple(int(x > 0) for x in d['C'][i]) for i in d['rest']}
    four_ok &= (len(Sset) == 70 and all(sum(s) == 4 for s in Sset))
say("   the 70 roots <-> the 70 four-subsets S of the eight objects (root = sum_(i in S) e_i = -sum_(i not in S) e_i; 35 pairs +-):", four_ok)
RES['A7_structure_ok'] = bool(all(d['okG'] and d['okS'] and d['st'] and d['fr'] and d['od'] for d in DATA) and four_ok)
# index of A7 + A1(theta) in E8, quotient cyclic of order 4
sn_all = []
for d in DATA[:]:
    M = sp.Matrix([list(map(int, R[c])) for c in d['chain']] + [list(map(int, th))])
    snf = smith_normal_form(M, domain=sp.ZZ)
    sn_all.append(tuple(abs(int(snf[i, i])) for i in range(8)))
say("Smith normal form of (7 chain roots of A7, theta) in the simple-root basis of E8, over all 36 A7:", sorted(set(sn_all)), "=> E8 / (A7 + A1) is Z_4 (cyclic of order 4): index 4 =", int(np.prod(sn_all[0])), "(sqrt(det A7 x det A1 / det E8) = sqrt(8 x 2) = 4)")
RES['index4_cyclic'] = bool(len(set(sn_all)) == 1 and sn_all[0] == (1, 1, 1, 1, 1, 1, 1, 4))
# the standard one from the affine E8 diagram, node of mark 4 removed
a0E8 = NEG[thI]
std = [unit(2), unit(4), unit(5), unit(6), unit(7), unit(8), a0E8]
okc = all(PR[std[a], std[b]] == (2 if a == b else (-1 if abs(a - b) == 1 else 0)) for a in range(7) for b in range(7))
orth1 = all(PR[unit(1), s] == 0 for s in std)
Msn = smith_normal_form(sp.Matrix([list(map(int, R[c])) for c in std] + [list(map(int, R[unit(1)]))]), domain=sp.ZZ)
say("affine E8 (Bourbaki, marks 2,3,4,6,5,4,3,2 on nodes 1..8, extended node 0 = -theta, mark 1) with node 3 (mark 4, the node between nodes 1 and the hub 4) removed:",
    "A1 = {alpha_1} and the chain A7 = (alpha_2, alpha_4, alpha_5, alpha_6, alpha_7, alpha_8, alpha_0 = -theta):", okc, ", A1 orthogonal:", orth1,
    "; Smith form", [abs(int(Msn[i, i])) for i in range(8)], "(index 4, Z_4). (The other mark-4 node, 6, leaves A3 + D5, not A7 + A1.)")
say("   Here A1 = alpha_1, not theta; the A7 + A1 pairs of E8 are one W(E8)-class. The pair with A1 = theta inside E7_L: the extended E7 diagram (marks 1,2,3,4,3,2,1, 2 at the branch) with the node of mark 2 on the branch removed leaves the chain",
    "(-theta_7, alpha_1, alpha_3, alpha_4, alpha_5, alpha_6, alpha_7), theta_7 = the highest root of E7 above:", ok_chain, "; its simple roots in E8 coordinates:", [[int(x) for x in R[c]] for c in chain0])
RES['std_A7_chain'] = [[int(x) for x in R[c]] for c in chain0]
i_std = A7S.index(A0)
say("   (it is A7 number", i_std, "in the list of 36)")

# ------------------------------------------------------------------ 2. which A7 is natural
say("\n== 2. the 36 A7 against the tick, b, gamma, the labels")
Wmat = W_MAT.astype(np.int64)
def mpow(M, k):
    out = np.eye(8, dtype=np.int64)
    for _ in range(k): out = M @ out
    return out
W15 = mpow(Wmat, 15); W10 = mpow(Wmat, 10); W6 = mpow(Wmat, 6)
gam = [i for i in range(240) if (W15 @ R[i] == -R[i]).all()]
rk = np.linalg.matrix_rank((W15 - np.eye(8)).astype(float))
gI = gam[0]
say("W^15 - 1 has rank", rk, "(a reflection); roots with W^15 r = -r:", [[int(x) for x in R[g]] for g in gam], "; <gamma,theta> =", [int(PR[g, thI]) for g in gam],
    "; W^15 = s_gamma:", (refl8_root(R[gI]) == W15).all(), "; <gamma,b> =", int(R[gI] @ C8 @ bvec), "; <b,theta> =", int(bvec @ C8 @ th), "; <b,b> =", int(bvec @ C8 @ bvec))
say("   gamma is NOT in E7_L (pairs +-1 with theta); the roots theta and gamma span an A2. The three clocks W^15, W^10, W^6 do not fix theta; W theta = -alpha_8.")
bv = [F(int(x), 8) for x in (bvec @ C8 @ np.array(DATA[0]['E8i']).T)]
Wperm = [np.array([IDX[tuple(int(x) for x in (mpow(Wmat, k) @ r))] for r in R]) for k in range(0, 30)]
# (d) invariance
presW = {}
for ai, d in enumerate(DATA):
    for k in range(1, 30):
        if frozenset(int(Wperm[k][i]) for i in d['A']) == d['A']: presW.setdefault(ai, []).append(k)
say("(d) A7 preserved as a set by some W^k, k = 1..29:", presW, "(none: an A7 has orthogonal complement the line of theta in E8, and W^k theta != +-theta for 0 < k < 30)")
C7 = word8([4, 2, 3, 5, 1, 6, 7])
Cm7 = np.array([IDX[tuple(int(x) for x in (C7 @ r))] for r in R])
o7 = None
Mk = np.eye(8, dtype=np.int64)
for k in range(1, 40):
    Mk = C7 @ Mk
    if (Mk == np.eye(8, dtype=np.int64)).all(): o7 = k; break
say("E7's own turn c_7 = s7 s6 s1 s5 s3 s2 s4 (order of the nine-reflection day restricted to nodes 1..7; the hub first): order", o7, "; fixes theta:", (C7 @ th == th).all(), "; c_7^9 = -1 on E7_L:", all((mpow(C7, 9) @ R[i] == -R[i]).all() for i in L))
C7perm = [np.arange(240)]
for k in range(1, o7): C7perm.append(Cm7[C7perm[-1]])
presC = {}
for ai, d in enumerate(DATA):
    ks = [k for k in range(1, o7) if frozenset(int(C7perm[k][i]) for i in d['A']) == d['A']]
    presC[ai] = ks
cnt = collections.Counter(tuple(v) for v in presC.values())
say("   A7 preserved (as a set) by powers of c_7:", dict((str(k), c) for k, c in cnt.items()), "(k = 9 is -1: preserves every A7)")
orbC = []; seen = set()
for ai, d in enumerate(DATA):
    if ai in seen: continue
    o = []; cur = d['A']
    for k in range(o7):
        cur2 = frozenset(int(C7perm[k][i]) for i in d['A']); o.append(A7S.index(cur2) if cur2 in orbitA else -1)
    ids = sorted(set(o)); seen |= set(ids); orbC.append(ids)
say("   orbits of <c_7> on the 36 A7s: sizes", sorted(len(o) for o in orbC), "(orbit of c_7 acting on the sets)")
RES['A7_preserved_by_W'] = presW; RES['A7_orbits_c7'] = sorted(len(o) for o in orbC)

# invariants per A7
def pattern(vals):
    s = sorted(vals)
    d = [s[i + 1] - s[i] for i in range(7)]
    ap = len(set(d)) == 1
    return ap
bnums = []; gnums = []
for ai, d in enumerate(DATA):
    bn = tuple(sorted(F(int(x), 8) for x in (bvec @ C8 @ d['E8i'].T)))
    gn = tuple(sorted(F(int(x), 8) for x in (R[gI] @ C8 @ d['E8i'].T)))
    cn = lambda ms: max(ms, tuple(sorted(-x for x in ms)))      # objects vs anti-objects (e_i or -e_i): the sign of an A7's objects is a convention
    bn = cn(bn); gn = cn(gn)
    d['bn'] = bn; d['gn'] = gn
    bnums.append(bn); gnums.append(gn)
cb = collections.Counter(bnums)
say("(objects e_i and anti-objects -e_i are both valid for an A7: the multisets are taken up to an overall sign)")
say("multiset of the eight pairings <b, e_i> (b the day's vector, <b,b> = 30, <b,theta> = +-1; sum = 0):", len(cb), "distinct multisets among the 36 A7s")
for ms, c in sorted(cb.items(), key=lambda t: -t[1])[:12]:
    say("    ", c, "x", [str(x) for x in ms], "| integers:", all(x.denominator == 1 for x in ms), "| arithmetic progression:", pattern(ms), "| distinct values:", len(set(ms)), "| sum of squares", sum(x * x for x in ms), "(= |b_L|^2 = 30 - 1/2 = 59/2)")
RES['b_multisets'] = [dict(count=c, values=[str(x) for x in ms]) for ms, c in cb.items()]
cg = collections.Counter(gnums)
say("multiset of <gamma, e_i>:", len(cg), "distinct; the top:", [(c, [str(x) for x in ms]) for ms, c in sorted(cg.items(), key=lambda t: -t[1])[:4]])
# pair of objects of gamma: gamma = s(e_i+e_j) + eps theta/2
# kinds, old labels
def kold(i):
    s = lh.classify_root(ROOTS[i])
    return 'matter' if s.startswith('matter') else s
KO = [kold(i) for i in range(240)]
say("old labels (CRY-213 conventions) on E7_L:", dict(collections.Counter(KO[i] for i in L)), "; on the 112 odd roots:", dict(collections.Counter(KO[i] for i in odd)))
# tick frame: still A4 = roots with W^6 r = r
Sst = [i for i in range(240) if (W6 @ R[i] == R[i]).all()]
say("still roots (W^6 r = r):", len(Sst), "(A4: 20); b in their span: W b = b")
wg2 = np.array([random.randint(1, 10**6) for _ in range(8)], dtype=np.int64)
posS = [i for i in Sst if int(R[i] @ wg2) > 0]
smp = [p for p in posS if not any(IDX.get(tuple(int(x) for x in (R[p] - R[q])), -1) in set(posS) for q in posS if q != p)]
ends = [s for s in smp if sum(1 for t in smp if PR[s, t] == -1) == 1]
chS = [ends[0]]
while len(chS) < 4:
    chS.append([t for t in smp if PR[chS[-1], t] == -1 and t not in chS][0])
c5 = [sum((5 - (k + 1)) * R[chS[k]] for k in range(4))]
for i in range(4): c5.append(c5[-1] - 5 * R[chS[i]])
c5 = np.array(c5, dtype=np.int64)       # 5 c_i
bc = [F(int(x), 5) for x in (c5 @ C8 @ bvec)]
if sorted(bc) == [-3, -3, 2, 2, 2]: sgn = 1
elif sorted(bc) == [-2, -2, -2, 3, 3]: sgn = -1; c5 = -c5; bc = [-x for x in bc]
else: sgn = 0
say("still A4 objects c_1..c_5 (norm 4/5): <b,c_i> =", [str(x) for x in bc], "(sign flip of the objects:", sgn == -1, ")")
col_obj = [i for i in range(5) if bc[i] == 2]; wk_obj = [i for i in range(5) if bc[i] == -3]
Ycp = (R @ C8 @ c5.T)                     # 5 <alpha, c_i>
def ktick(i):
    y = [F(int(Ycp[i, k]), 5) for k in range(5)]
    f = sum(F(int(bc[k])) * y[k] for k in range(5)); Yp = f / 6
    assert f == F(int(R[i] @ C8 @ bvec))
    vc = [y[k] for k in col_obj]; m = sum(vc) / 3; vc = sorted(x - m for x in vc)
    if all(x == 0 for x in vc): cd = '1'
    elif vc == [F(-1, 3), F(-1, 3), F(2, 3)]: cd = '3'
    elif vc == [F(-2, 3), F(1, 3), F(1, 3)]: cd = '3b'
    elif vc == [-1, 0, 1]: cd = '8'
    else: cd = 'x' + str(tuple(str(x) for x in vc))
    t3 = (y[wk_obj[0]] - y[wk_obj[1]]) / 2
    wd = {0: '1', F(1, 2): '2', F(-1, 2): '2', 1: '3', -1: '3'}.get(t3, 'x')
    return (cd, wd, str(Yp))
KT = [ktick(i) for i in range(240)]
say("tick-frame kinds (colour dim from the three b = 2 objects, weak dim from the two b = -3 objects, Y' = <alpha,b>/6), over the 240:", len(set(KT)), "kinds;",
    "colour dims:", dict(collections.Counter(k[0] for k in KT)), "; weak dims:", dict(collections.Counter(k[1] for k in KT)))
def hist(idxs, K): return tuple(sorted(collections.Counter(K[i] for i in idxs).items()))
for ai, d in enumerate(DATA):
    d['ko56'] = hist(sorted(d['A']), KO); d['ko70'] = hist(d['rest'], KO)
    d['kt56'] = hist(sorted(d['A']), KT); d['kt70'] = hist(d['rest'], KT)
    d['mat56'] = sum(1 for i in d['A'] if KO[i] == 'matter'); d['mat70'] = sum(1 for i in d['rest'] if KO[i] == 'matter')
    d['car56'] = sum(1 for i in d['A'] if KO[i] == 'room_carrier')
cm = collections.Counter((d['mat56'], d['mat70']) for d in DATA)
say("old labels: number of matter roots among the 56 steps and the 70 fours, over the 36 A7s: (steps, fours): count =", dict(cm))
say("   distinct old-kind histograms (56, 70):", len(set((d['ko56'], d['ko70']) for d in DATA)), "; distinct tick-frame histograms:", len(set((d['kt56'], d['kt70']) for d in DATA)))
mn = min(range(36), key=lambda a: DATA[a]['mat56'])
say("   fewest matter roots among the 56:", DATA[mn]['mat56'], "(A7 number", mn, ") ; most:", max(d['mat56'] for d in DATA))
RES['old_matter_56_70'] = {str(k): v for k, v in cm.items()}
# correlation of invariants with the b multiset classes
cls = collections.defaultdict(list)
for ai, d in enumerate(DATA): cls[d['bn']].append(ai)
say("classes by b-multiset: (class size, mat56, mat70 set, tick histograms distinct):",
    [(len(v), sorted({DATA[a]['mat56'] for a in v}), sorted({DATA[a]['mat70'] for a in v}), len({(DATA[a]['kt56'], DATA[a]['kt70']) for a in v})) for v in cls.values()])
# W(E6) = stabiliser of theta and gamma in W(E8): orbits on the 36
E6r = [i for i in L if PR[i, gI] == 0]
say("roots orthogonal to theta and gamma:", len(E6r), "(E6: 72); orbits of its Weyl group on the 36 A7s:")
orbE = []; seenE = set()
for ai, d in enumerate(DATA):
    if ai in seenE: continue
    orbit_ = {d['A']}; fr = [d['A']]
    while fr:
        nf = []
        for A in fr:
            for r in E6r:
                B = frozenset(int(PERM[r][i]) for i in A)
                if B not in orbit_: orbit_.add(B); nf.append(B)
        fr = nf
    ids = sorted(A7S.index(A) for A in orbit_); seenE |= set(ids); orbE.append(ids)
say("   sizes", sorted(len(o) for o in orbE), "; each orbit has one b-multiset:", all(len({DATA[a]['bn'] for a in o}) == 1 for o in orbE), "; each has one gamma-multiset:", all(len({DATA[a]['gn'] for a in o}) == 1 for o in orbE))
RES['E6_orbits_A7'] = sorted(len(o) for o in orbE)

# ------------------------------------------------------------------ the copies' carriers against the 36
say("\n== 2c. the four copies (CRY-983, CRY-985): tau_j and their carriers tau_i - tau_j against E7_L")
tau = [tuple(F(x) for x in ln8.TAU8[j]) for j in (1, 2, 3, 4)]
def to_root(v):
    assert all(x.denominator == 1 for x in v), v
    return IDX[tuple(int(x) for x in v)]
carr = {}
for i in range(4):
    for j in range(4):
        if i != j: carr[(i + 1, j + 1)] = to_root(tuple(a - b for a, b in zip(tau[i], tau[j])))
tdth = [ip8(t, tuple(int(x) for x in th)) for t in tau]
say("<tau_j, theta> =", [str(x) for x in tdth], "(tau_j orthonormal); carriers tau_i - tau_j: <., theta> =", {f"{i}{j}": int(gth[carr[(i, j)]]) for (i, j) in carr if i < j},
    "; tau_3 - tau_4 = theta:", carr[(3, 4)] == thI)
inL = [k for k, v in carr.items() if v in Lset]
say("   carriers orthogonal to theta (in E7_L):", inL, "=> the A3 of the carriers is NOT inside E7_L: it contains theta itself (tau_3 - tau_4); only +-(tau_1 - tau_2) lies in E7_L; the A3 splits as A1(theta) + A1(tau_1 - tau_2) + 8 odd roots")
RES['carriers_in_E7L'] = [list(k) for k in inL]
tau12 = carr[(1, 2)]
cont = [ai for ai, d in enumerate(DATA) if tau12 in d['A']]
say("A7s (of 36) containing the root tau_1 - tau_2 among their 56:", len(cont), "(= 36 x 56/126 = 16)", "; their matter counts (old labels) among the 56:", collections.Counter(DATA[a]['mat56'] for a in cont),
    "; among all 36 the matter-count split:", collections.Counter(d['mat56'] for d in DATA), "; the A7 of the 16 with mat56 = 24 equal the 16 containing tau_1 - tau_2:", sorted(cont) == sorted(a for a, d in enumerate(DATA) if d['mat56'] == 24))
# projections of the tau_j on E7_L
say("   projections of tau_j on E7_L (tau_j - <tau_j,theta> theta/2): norms", [str(1 - x * x / 2) for x in tdth], "(1, 1, 1/2, 1/2): none has the norm 7/8 of an object, none is a root or a half-root: the copies' tetrahedron is not read off the eight objects")
# in each A7 containing tau12: the objects (a,b) with tau1 - tau2 = e_a - e_b; odd carriers = pairs
rows_ = []
for a in cont:
    d = DATA[a]
    c = d['C'][tau12]
    ia = [i for i in range(8) if c[i] == 8][0]; ib = [i for i in range(8) if c[i] == -8][0]
    pairs = set()
    for k in [(1, 3), (2, 3), (1, 4), (2, 4)]:
        cc = d['C'][carr[k]]
        sg = 1 if max(cc) == 6 else -1
        pairs.add((tuple(i for i in range(8) if cc[i] * sg == 6), sg, int(gth[carr[k]])))
    rows_.append((ia, ib, sorted(pairs)))
objs_used = [len({i for p in r[2] for i in p[0]} | {r[0], r[1]}) for r in rows_]
say("   in each of those 16: tau_1 - tau_2 = e_a - e_b; the 8 odd carriers are pairs of objects: the objects used (a, b and the pairs) number", collections.Counter(objs_used),
    "(3 objects a, b, c with tau_i - tau_3 = +-(e_i + e_c) - theta/2 type: the copies use three objects, not four)")
RES['carrier_objects_used'] = dict(collections.Counter(objs_used))

# ------------------------------------------------------------------ the space side E7_S
say("\n== 3a. the space-side E7: 56 steps n_i - n_j and 70 half-sums h_S = N_S - N_8/2 of the eight links (Gram 1 - J)")
Gl = sp.Matrix(8, 8, lambda i, j: 0 if i == j else -1)
def lip(c1, c2):               # exact form of 1 - J : c1^T (I - J) c2 ... Gram of n is 1 - J with diagonal 0? (n null: diagonal 0, off -1) = -(J - I)
    return -(sum(c1) * sum(c2)) + sum(c1[i] * c2[i] for i in range(8))
nn = [tuple(F(int(i == j)) for j in range(8)) for i in range(8)]
assert all(lip(nn[i], nn[j]) == (0 if i == j else -1) for i in range(8) for j in range(8))
N8c = tuple(F(1) for _ in range(8))
SPACE = []
for i in range(8):
    for j in range(8):
        if i != j: SPACE.append(tuple(F(int(k == i) - int(k == j)) for k in range(8)))
for S in itertools.combinations(range(8), 4):
    # h_S = N_S - N_8/2 = (1/2)(sum_S n - sum_(not S) n)
    SPACE.append(tuple(F(1, 2) if k in S else F(-1, 2) for k in range(8)))
SPACE_SET = set(SPACE)
say("count:", len(SPACE), "(56 + 70); sum of coefficients 0 (orthogonal to N_8):", all(sum(c) == 0 for c in SPACE), "; <N_8,N_8> =", lip(N8c, N8c), "; norms:", {str(lip(c, c)) for c in SPACE}, "(on the sum-zero space the form 1 - J is the plain sum of squares)")
pairs_ = {lip(a, b) for a in SPACE for b in SPACE}
say("all pairings in", sorted(str(x) for x in pairs_), "(integers -2..2:", all(x.denominator == 1 and abs(x) <= 2 for x in pairs_), ")")
clos = True
for r in SPACE:
    for v in SPACE:
        w = tuple(v[k] - lip(v, r) * r[k] for k in range(8))
        if w not in SPACE_SET: clos = False; break
    if not clos: break
say("closed under all 126 reflections s_r(v) = v - <v,r> r (126 x 126 checked exactly):", clos, "; minus every root is a root:", all(tuple(-x for x in c) in SPACE_SET for c in SPACE))
# simple system and Cartan matrix, type
wsp = [F(random.randint(1, 10**6)) for _ in range(8)]
posc = [c for c in SPACE if sum(c[k] * wsp[k] for k in range(8)) > 0]
posset = set(posc)
simp = [p for p in posc if not any(tuple(p[k] - q[k] for k in range(8)) in posset for q in posc if q != p)]
Cs = sp.Matrix(len(simp), len(simp), lambda i, j: int(lip(simp[i], simp[j])))
deg = [sum(1 for j in range(7) if j != i and Cs[i, j] != 0) for i in range(7)]
br = [i for i in range(7) if deg[i] == 3]
def arm(start, prev):
    n_ = 1; cur = start; pv = prev
    while True:
        nx = [j for j in range(7) if j != cur and j != pv and Cs[cur, j] != 0]
        if not nx: return n_
        pv, cur = cur, nx[0]; n_ += 1
arms = sorted(arm(j, br[0]) for j in range(7) if j != br[0] and Cs[br[0], j] != 0) if br else None
say("simple system of the 126: size", len(simp), "positive roots", len(posc), "(= 63); Cartan determinant", Cs.det(), "(E7: 2); simply laced tree with one branch node and arms of length", arms, "= (1, 2, 3): E7")
RES['E7_S'] = dict(n=len(SPACE), closed=clos, det=int(Cs.det()), arms=arms, pairings=sorted(str(x) for x in pairs_))

# ------------------------------------------------------------------ 3b. the map phi: for a chosen A7 and bijection sigma
say("\n== 3b. the map phi: E7_L -> E7_S, alpha -> sum_i <alpha, e_i> n_(sigma i)")
def phi_vec(d, sigma, ridx):
    """space-side coefficient vector on n_1..n_8 of root index ridx: coefficient on link sigma(i) = <alpha, e_i>"""
    c = [F(int(x), 8) for x in d['C'][ridx]]
    out = [F(0)] * 8
    for i in range(8): out[sigma[i]] = c[i]
    return tuple(out)
def check_phi(d, sigma):
    img = {i: phi_vec(d, sigma, i) for i in L}
    ok_set = {img[i] for i in L} == SPACE_SET and len(set(img.values())) == 126
    ok_iso = all(lip(img[i], img[j]) == int(PR[i, j]) for i in L for j in L)
    ok_steps = all(img[i] == tuple(F(int(k == sigma[a]) - int(k == sigma[b])) for k in range(8)) for i in d['A'] for a in [list(d['C'][i]).index(8)] for b in [list(d['C'][i]).index(-8)])
    return ok_set, ok_iso, ok_steps
d0 = DATA[i_std]
sg0 = list(range(8))
ck = check_phi(d0, sg0)
say("A7 of the extended E7 diagram, objects e_1..e_8 -> links n_1..n_8:", "image = the 126 space roots (bijection):", ck[0], "; isometry on all 126 x 126 pairings:", ck[1], "; phi(e_i - e_j) = n_i - n_j:", ck[2])
say("   Because e_i . e_j = delta_ij - 1/8 and sum e_i = 0, a root alpha = sum_i <alpha,e_i> e_i and <alpha,beta> = sum_i <alpha,e_i><beta,e_i>: so phi sends a label to its own pairing vector read as amplitudes on the links; the isometry is automatic for every A7 and every bijection sigma (the freedom, see below).")
allok = all(check_phi(d, list(np.random.RandomState(a).permutation(8))) == (True, True, True) for a, d in enumerate(DATA))
say("   checked for all 36 A7 with a random bijection each:", allok)
RES['phi_isometry_all36'] = bool(allok)
# extension to odd labels
od_tab = collections.defaultdict(list)
for i in odd:
    c = d0['C'][i]; sgn = 1 if max(c) == 6 else -1
    pair = tuple(k for k in range(8) if c[k] * sgn == 6)
    od_tab[(pair, sgn, int(gth[i]))].append(i)
say("odd labels (<alpha,theta> = +-1) for this A7: alpha = s (e_i + e_j) + (eps/2) theta, key (pair {i,j}, s, eps):", len(od_tab), "keys of 28 x 2 x 2 = 112, each exactly once:", all(len(v) == 1 for v in od_tab.values()) and len(od_tab) == 112,
    "; all four (s, eps) occur at every pair:", all(len({(s, e) for (p_, s, e) in od_tab if p_ == p}) == 4 for p in {k[0] for k in od_tab}))
say("   norms: <e_i + e_j, e_i + e_j> = 3/2 and (eps/2)^2 <theta,theta> = 1/2, total 2; phi(e_i + e_j) = n_i + n_j - N_8/4 is the projection of n_i + n_j on the seven space directions")
npr = lip(tuple(nn[0][k] + nn[1][k] - F(1, 4) for k in range(8)), tuple(nn[0][k] + nn[1][k] - F(1, 4) for k in range(8)))
say("   <n_i + n_j - N_8/4, same> =", npr, "(3/2); <n_i + n_j, same> =", lip(tuple(nn[0][k] + nn[1][k] for k in range(8)), tuple(nn[0][k] + nn[1][k] for k in range(8))), "(-2: the plain sum of two links is an imaginary root)")
# theta
say("theta (E8 root, <theta,theta> = 2) and N_8 (<N_8,N_8> = -56 = -28 x 2): over Q no isometry E8 -> L_8 (signatures (8,0) vs (7,1)); theta -> N_8/sqrt(28) is an ANTI-isometry (norm -2); theta -> i N_8/sqrt(28) is an isometry of the complexification.")
RES['theta_N8'] = dict(theta2=2, N8_2=-56, ratio=-28)

# ------------------------------------------------------------------ 3c. Phi on E16 tensor Q, the index
say("\n== 3c. Phi = (phi on E7_L) + (phi^-1 on E7_S) + R on the plane (theta, N_8): a rational isometry of E16 tensor Q; the index against E16")
GS = sp.diag(sp.Matrix(C8.tolist()), sp.Matrix(8, 8, lambda i, j: 0 if i == j else -1))      # split Gram: E8 | links
def vec16(a=None, c=None):
    return sp.Matrix([sp.Rational(x) for x in (list(a) if a is not None else [0] * 8)] + [sp.Rational(x) for x in (list(c) if c is not None else [0] * 8)])
def build_Phi(d, sigma, x, y, eta, sgn=1):
    ch = d['chain']
    La = [vec16(a=[int(z) for z in R[c_]]) for c_ in ch]
    Sa = [vec16(c=[(1 if k == sigma[i] else (-1 if k == sigma[i + 1] else 0)) for k in range(8)]) for i in range(7)]
    thv_ = vec16(a=[int(z) for z in th]); Nv = vec16(c=[1] * 8)
    Rth = sgn * (x * thv_ + y * Nv); RN = sgn * eta * (28 * y * thv_ + x * Nv)
    Bm = sp.Matrix.hstack(*(La + [thv_] + Sa + [Nv]))
    Bp = sp.Matrix.hstack(*(Sa + [Rth] + La + [RN]))
    return Bp * Bm.inv()
def covol(cols):
    rows = [list(c) for c in cols]
    det = 1
    for col in range(16):
        rows = [r for r in rows if any(r)]
        while True:
            nz = [r for r in rows if r[col] != 0]
            if len(nz) <= 1: break
            p = min(nz, key=lambda r: abs(r[col]))
            for r in nz:
                if r is p: continue
                q = r[col] // p[col]
                for k in range(16): r[k] -= q * p[k]
        nz = [r for r in rows if r[col] != 0]
        det *= abs(nz[0][col]); rows.remove(nz[0])
    return det
def lcm_list(xs):
    out = 1
    for v in xs: out = out * v // sp.igcd(out, v)
    return int(out)
def index_of(P):
    D = lcm_list([sp.Rational(v).q for v in P])
    cols = [[int(D * P[i, j]) for i in range(16)] for j in range(16)] + [[D if i == j else 0 for i in range(16)] for j in range(16)]
    cv = covol(cols)
    return sp.Rational(D ** 16, cv)
sigma = list(range(8))
Phi = build_Phi(d0, sigma, sp.Integer(1), sp.Integer(0), 1)
isoP = (Phi.T * GS * Phi == GS)
say("Phi (R = identity on the plane (theta, N_8); A7 = extended-E7 chain; sigma = identity): isometry of the split Gram (E8 | 1 - J):", isoP, "; Phi^2 = 1:", Phi * Phi == sp.eye(16), "; det Phi =", Phi.det())
say("   Phi E7_L = E7_S and Phi E7_S = E7_L (as sets of roots):", all(tuple(Phi * vec16(a=[int(z) for z in R[i]])) [8:] in [tuple(sp.Rational(x) for x in c) for c in SPACE] for i in L))
ind_id = index_of(Phi)
say("   index [E16 : E16 cap Phi(E16)] for R = identity:", ind_id, "(= [E16 + Phi E16 : E16]; 1 would mean Phi preserves the lattice)")
res_idx = {}
for (nm, x, y, eta, sgn) in [("R = 1", 1, 0, 1, 1), ("R = s_N (N -> -N, theta fixed)", 1, 0, -1, 1), ("R = s_theta (theta -> -theta, N fixed)", 1, 0, -1, -1), ("R = -1", 1, 0, 1, -1)]:
    P = build_Phi(d0, sigma, sp.Integer(x), sp.Integer(y), eta, sgn)
    assert P.T * GS * P == GS
    res_idx[nm] = int(index_of(P))
say("   R in the four sign choices:", res_idx)
best = None
for q in range(1, 17):
    for p in range(-16, 17):
        if p == 0 or sp.igcd(abs(p), q) != 1: continue
        t = sp.Rational(p, q)
        den = 1 - 28 * t * t
        if den == 0: continue
        x = (1 + 28 * t * t) / den; y = 2 * t / den
        for eta in (1, -1):
            P = build_Phi(d0, sigma, x, y, eta, 1)
            ii = int(index_of(P))
            if best is None or ii < best[0]: best = (ii, t, eta)
say("   rational 'boosts' of the plane: R(theta) = x theta + y N_8 with x^2 - 28 y^2 = 1, t = p/q (|p| <= 16, q <= 16), best index found:", best[0], "at t =", best[1], "eta =", best[2],
    "(none beats the sign choices:", best[0] >= min(res_idx.values()), ")")
RES['Phi_index'] = dict(signs=res_idx, best_boost=[best[0], str(best[1]), best[2]], isometry=bool(isoP))
# what the index is made of: the 112 odd labels and 70 fours leave the lattice
im_odd = [tuple(Phi * vec16(a=[int(z) for z in R[i]])) for i in odd[:4]]
say("   Phi on an odd root: E8 part eps/2 theta (denominator 2) and link part s(n_i + n_j) - s N_8/4 (denominator 4); on the 70 fours phi gives h_S with denominator 2: all leave E16 (the links' lattice L_8 contains n_i - n_j but not h_S, N_8/2, N_8/4)")
# the E16 lattice versus the fours: smallest multiple
say("   Phi(alpha) in E16 for how many of the 240 roots of E8 (R = 1):", sum(1 for i in range(240) if all(v.q == 1 for v in Phi * vec16(a=[int(z) for z in R[i]]))), "; for the 56 steps of A7:", sum(1 for i in d0['A'] if all(v.q == 1 for v in Phi * vec16(a=[int(z) for z in R[i]]))), "; for the 70 fours:", sum(1 for i in d0['rest'] if all(v.q == 1 for v in Phi * vec16(a=[int(z) for z in R[i]]))))
say("   WHY no R can give index 1 (by hand, exact inputs from run 1848): E16 cap (E7_L tensor Q) = the E7 lattice (126 roots, det 2); E16 cap (E7_S tensor Q) = the lattice of L_8 orthogonal to N_8 = A7 (det 8). Any lattice-preserving Phi swapping the two spaces would map one onto the other: det 2 against det 8. And directly: the 70 fours are roots of E8, in E16, and Phi sends them to h_S, which have half-integer link coefficients and no E8 part: not in E16 for every R (R acts on the plane only).")
RES['Phi_no_lattice_map'] = "E7 lattice det 2 vs A7 lattice det 8; 70 fours go to h_S not in E16"

# ------------------------------------------------------------------ 3d. the ticks, conjugated
say("\n== 3d. what Phi does to the ticks, and the Coxeter element of E7 transported to the seven space directions")
n16 = 16
def cartanE(n_):
    Cm = np.zeros((n_, n_), dtype=np.int64)
    for i in range(n_): Cm[i, i] = 2
    ed = [(1, 3), (3, 4), (4, 2), (4, 5), (5, 6), (6, 7), (7, 8)] + [(m, m + 1) for m in range(8, n_)]
    for a, b in ed: Cm[a - 1, b - 1] = Cm[b - 1, a - 1] = -1
    return Cm
C16 = cartanE(16); Id16 = np.eye(16, dtype=np.int64)
rs16 = lambda i: Id16 - np.outer(Id16[i - 1], C16 @ Id16[i - 1])
rr16 = lambda r: Id16 - np.outer(np.asarray(r, dtype=np.int64), C16 @ np.asarray(r, dtype=np.int64))
thv16 = np.zeros(16, dtype=np.int64); thv16[:8] = THETA8
dl = [thv16 + Id16[8]]
for j in range(1, 8): dl.append(dl[-1] + Id16[8 + j])
nl16 = [-x for x in dl]
Bs16 = np.vstack([Id16[:8]] + [nl16[j][None, :] for j in range(8)])
Bt16 = Bs16.T.astype(float); Bti16 = np.linalg.inv(Bt16)
split16 = lambda M: np.rint(Bti16 @ M @ Bt16).astype(np.int64)
C8w = Id16.copy()
for kk in OUT_ORDER_8: C8w = rs16(kk) @ C8w
beta16 = [-nl16[j] - thv16 for j in range(8)]
Tj = [split16(rr16(beta16[j]) @ C8w) for j in range(8)]
Tj_sp = [sp.Matrix(M.tolist()) for M in Tj]
okT = all((Tj_sp[j].T * GS * Tj_sp[j] == GS) for j in range(8))
say("T_j in the split basis are isometries of (E8 | 1 - J):", okT, "; T_1 on theta, N_8: T_1 theta =", [str(v) for v in Tj_sp[0] * vec16(a=[int(z) for z in th])][:16], "; T_1 N_8 =", [str(v) for v in Tj_sp[0] * vec16(c=[1] * 8)])
# block pattern in the decomposition (E7_L | theta | E7_S | N)
def decomposition_basis(d, sigma):
    La = [vec16(a=[int(z) for z in R[c_]]) for c_ in d['chain']]
    Sa = [vec16(c=[(1 if k == sigma[i] else (-1 if k == sigma[i + 1] else 0)) for k in range(8)]) for i in range(7)]
    return sp.Matrix.hstack(*(La + [vec16(a=[int(z) for z in th])] + Sa + [vec16(c=[1] * 8)]))
Bd = decomposition_basis(d0, sigma); Bdi = Bd.inv()
def blocks(M):
    Mp = Bdi * M * Bd
    names = ['E7_L', 'theta', 'E7_S', 'N8']; rng_ = [range(0, 7), range(7, 8), range(8, 15), range(15, 16)]
    out = {}
    for a in range(4):
        for b in range(4):
            out[names[a] + "<-" + names[b]] = sum(1 for i in rng_[a] for j in rng_[b] if Mp[i, j] != 0)
    return out
bT = blocks(Tj_sp[0]); bPT = blocks(Phi * Tj_sp[0] * Phi.inv())
say("nonzero entries by block of T_1 in (E7_L, theta, E7_S, N8) coordinates:", {k: v for k, v in bT.items() if v})
say("   and of Phi T_1 Phi^-1:", {k: v for k, v in bPT.items() if v}, "; Phi T_1 Phi^-1 integral on E16:", all(v.q == 1 for v in (Phi * Tj_sp[0] * Phi.inv())), "(it is an isometry of Phi(E16), not of E16)")
say("   T_j does not preserve E7_L (W theta = -alpha_8, so it moves theta^perp): it mixes the label E7 with theta and the links; Phi T_j Phi^-1 mixes the space E7 with N_8 and the labels: no 'tick of the seven space directions alone'. The part of the walk that does fix theta is the Weyl group of E7 (the stabiliser of theta in W(E8)).")
RES['T_blocks'] = dict(T1=bT, PhiT1Phi=bPT)
# Coxeter element of E7 transported
def c_vec(i): return tuple(F(int(x), 8) for x in d0['C'][i])
say("E7's own turn c_7 (order 18, hub first), transported by phi (A7 = extended-E7 chain): psi = phi c_7 phi^-1 acts on the 126 space roots through alpha -> c_7 alpha:")
orbs = []; seen_r = set()
for i in L:
    if i in seen_r: continue
    o = [i]; j = int(Cm7[i])
    while j != i: o.append(j); j = int(Cm7[j])
    seen_r |= set(o); orbs.append(o)
A_s = d0['A']
say("   rings of psi on the 126:", sorted(len(o) for o in orbs), "(7 rings of 18; c_7 has no fixed root); in each ring the number of steps (n_i - n_j) and of fours:", sorted((sum(1 for r in o if r in A_s), sum(1 for r in o if r not in A_s)) for o in orbs))
fx = {k: sum(1 for i in L if int(C7perm[k][i]) == i) for k in range(1, 18)}
f4 = {k: sum(1 for i in d0['rest'] if int(C7perm[k][i]) in set(d0['rest'])) for k in range(1, 18)}
say("   fixed roots of c_7^k (k = 1..17):", {k: v for k, v in fx.items() if v}, "(none for any k: c_7^6 fixes a line of vectors but no root); fours mapped to fours by c_7^k:", f4)
say("   c_7^9 = -1: h_S -> -h_S = h_(complement of S): the 2-clock turns every world into its complement (35 pairs);",
    "c_7^6 (order 3) maps", f4[6], "of 70 fours to fours; c_7^2 (order 9):", f4[2], "; c_7^3 (order 6):", f4[3])
nz = collections.Counter()
for ai, d in enumerate(DATA):
    nz[tuple(sorted((sum(1 for r in o if r in d['A']), sum(1 for r in o if r not in d['A'])) for o in orbs))] += 1
say("   over the 36 A7s the pattern of (steps, fours) in the seven rings of c_7:", {str(k): v for k, v in nz.items()})
RES['c7_rings_36'] = {str(k): v for k, v in nz.items()}
# is c_7 in S_8? i.e. does c_7 preserve the A7 / permute the 8 objects
say("   c_7 maps this A7 to", len({frozenset(int(C7perm[k][i]) for i in d0['A']) for k in range(18)}), "different A7s (orbit of <c_7>, 9 of the 36 up to c_7^9 = -1): it does not permute the eight links; psi is in W(E7_S), not in the S_8 of the links")
pat_special = tuple(sorted(((6, 12), (6, 12), (6, 12), (8, 10), (8, 10), (8, 10), (14, 4))))
spec = []
for ai, d in enumerate(DATA):
    pt = tuple(sorted((sum(1 for r in o if r in d['A']), sum(1 for r in o if r not in d['A'])) for o in orbs))
    d['c7pat'] = pt
    if pt == pat_special: spec.append(ai)
say("   the 9 A7s with the special ring pattern (one c_7-orbit of A7s):", spec, "; their old matter count among the 56:", sorted({DATA[a]['mat56'] for a in spec}), "; contain tau_1 - tau_2:", [a in cont for a in spec].count(True), "of 9; b-multiset class sizes:", sorted(cb[DATA[a]['bn']] for a in spec))

# ------------------------------------------------------------------ 4. our world, the copies, candidates
say("\n== 4. our world: one four S_0 of the eight links; its label in E7_L")
singles = [ai for ai, d in enumerate(DATA) if cb[d['bn']] == 1]
say("A7s whose b-multiset is alone in its class:", singles, "-> values", [[str(x) for x in DATA[a]['bn']] for a in singles], "(a block of four equal values: <b,e_i> = -5/4 on four objects)")
def world_label(d, S):
    v = sum(d['E8i'][i] for i in S)
    assert (v % 8 == 0).all()
    return IDX[tuple(int(x) for x in (v // 8))]
def desc(ridx):
    return (KO[ridx], lh.copy_of(ROOTS[ridx]), KT[ridx], int(R[ridx] @ C8 @ bvec))
for a in singles:
    d = DATA[a]
    bnl = [F(int(x), 8) for x in (bvec @ C8 @ d['E8i'].T)]
    blk = [i for i in range(8) if bnl[i] == F(-5, 4)]
    rid = world_label(d, blk)
    say(f"   A7 {a}: block objects {blk} (b = -5/4 each); world S_0 = block: label alpha = sum of the four objects, <alpha,b> =", int(R[rid] @ C8 @ bvec), "; old kind", KO[rid], "copy", lh.copy_of(ROOTS[rid]),
        "; tick-frame (colour, weak, Y')", KT[rid], "; complementary world: label -alpha: old kind", KO[int(NEG[rid])], "copy", lh.copy_of(ROOTS[int(NEG[rid])]), "; tick-frame", KT[int(NEG[rid])], "; contains tau_1 - tau_2:", a in cont, "; c7 pattern special:", a in spec)
    RES[f'world_block_A7_{a}'] = dict(kind=KO[rid], copy=lh.copy_of(ROOTS[rid]), tick=list(KT[rid]), b=int(R[rid] @ C8 @ bvec), anti_kind=KO[int(NEG[rid])], anti_copy=lh.copy_of(ROOTS[int(NEG[rid])]))
# distribution of the 70 labels over kinds, for each A7 class
def worlds_hist(d):
    return collections.Counter((KO[i], int(R[i] @ C8 @ bvec)) for i in d['rest'])
h0 = worlds_hist(DATA[i_std])
say("worlds (the 70 labels) of the extended-E7 A7 by (old kind, day charge <alpha,b>): ", dict(sorted(h0.items(), key=lambda t: (t[0][0], t[0][1]))))
say("   old kinds of the 70 labels over all 36 A7s: (matter counts) ", dict(collections.Counter(d['mat70'] for d in DATA)), "; every one of the 70 is a root of E7_L: any of the 70 can be our world by the choice of the bijection (70 x 8 x ... = the freedom)")
# day charge of the 70 worlds: <b,alpha_S> = sum_S <b,e_i>
zero_days = collections.Counter(sum(1 for i in d['rest'] if int(R[i] @ C8 @ bvec) == 0) for d in DATA)
say("   number of the 70 worlds with day charge <alpha_S, b> = 0 (the day's reading of the cut), over the 36 A7s:", dict(zero_days))
# freedom count
say("   freedom: the root-system isometries E7_L -> E7_S form a torsor of W(E7), |W(E7)| = 2903040 = 36 (A7) x 2 (objects or anti-objects) x 8! (bijections); W(E7) on the label side fixes theta and the links (lattice automorphisms of E16), S_8 on the links too: so all phi are equivalent under automorphisms of E16 up to the choice of the root that is 'our world': the pairs (A7, four of its objects) = 36 x 70 = 2520 = 126 (the label root beta) x 20 (A7s not containing beta); mod the complement 35 or 63 label-pairs. Nothing in E16's lattice picks one; the extra structure (b, kinds) can.")
RES['freedom'] = dict(WE7=2903040, A7=36, orientations=2, bijections=40320, pairs_A7_four=2520)
# the S4 of the copies in W(E7)
sT = {}
for (i, j), r in carr.items():
    if i < j: sT[(i, j)] = r
pres = [k for k in sT if int(gth[sT[k]]) == 0]
say("The S_4 of the copies (reflections in tau_i - tau_j) meets W(E7) = Stab(theta) in", [k for k in pres], "i.e. the single transposition (12) = s_(tau_1 - tau_2); (34) = s_theta acts as the identity on E7_L; the dihedral Z_2 x Z_2 = <(12),(34)> preserves E7_L: on the objects it is one transposition (a b) of an A7 containing tau_1 - tau_2.")
say("   So the tetrahedron map g (g(tau_j - tau_k) = n_(5-j) - n_(5-k), CRY-985) is NOT phi on any A7 of the 36: g carries theta = tau_3 - tau_4 to the step n_2 - n_1 (spacelike, norm 2) while phi sends the label theta to the time direction N_8 (norm -56, anti-isometric); phi and g agree on the one root tau_1 - tau_2 -> n_4 - n_3 for a suitable sigma and nowhere else of the carriers.")
# does phi agree with g on tau_1 - tau_2 for sigma with sigma(a) = 4, sigma(b) = 3 : trivial
RES['g_vs_phi'] = "g and phi agree on tau_1-tau_2 only; g(theta) = n_2 - n_1 vs phi(theta) -> time"
# extended dictionary for the extended-E7 A7: kinds of the 28 pair-labels by (old kind) counts
dic = collections.defaultdict(collections.Counter)
for (pair, s_, e_), lst in od_tab.items(): dic[(s_, e_)][KO[lst[0]]] += 1
say("odd labels by (s, eps): old kinds", {str(k): dict(v) for k, v in dic.items()})
say("   steps n_i - n_j (56): old kinds", dict(collections.Counter(KO[i] for i in d0['A'])), "; fours (70):", dict(collections.Counter(KO[i] for i in d0['rest'])), "; tick-frame kinds of the 56:", dict(collections.Counter(KT[i][:2] for i in d0['A'])), "; of the 70:", dict(collections.Counter(KT[i][:2] for i in d0['rest'])))
json.dump(RES, open('<local-path>', 'w'), indent=1, default=str)
open('<local-path>', 'w').write("\n".join(OUT))
say("total time", round(time.time() - T0, 1), "s")
