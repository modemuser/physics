"""run2176: the second unit as a second holon.
A. Two (three, four) mutually adjacent pixels of the raster, a block of nucleon roots in each, and the closures
   through the edges between the pixels.   B. A closed four on the links of E17 with further members in E8'.
C. Parameter-free criteria scored against the measured table of run 2174.
Labels: the tick's frame (CRY-1885), standard order, five places.  Exact integers; nothing fitted.
Run: PYTHONPATH=. .venv/bin/python sims/run2176/run.py > sims/run2176/out.txt
"""
import sys, os, json, itertools, collections, csv, time
sys.dont_write_bytecode = True
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
import numpy as np
from physics import e8, tick

C = collections.Counter
RES = {}; FAILS = []; T0 = time.time()
def check(key, cond, detail=''):
    print(('OK   ' if cond else 'FAIL ') + key + ((' | ' + str(detail)) if detail != '' else ''), flush=True)
    RES[key] = {'ok': bool(cond), 'detail': str(detail)}
    if not cond: FAILS.append(key)
def say(*a): print(*a, flush=True)

# ================================================================ 0. objects (as runs 2172, 2174)
R = np.array(e8.ROOTS, dtype=np.int64); CA = np.array(e8.CARTAN, dtype=np.int64)
G = R @ CA @ R.T
ROOTS = [tuple(int(x) for x in r) for r in R]; IDX = {r: i for i, r in enumerate(ROOTS)}
idx = lambda v: IDX.get(tuple(int(t) for t in v), -1)
WT = np.array(tick.tick_matrix(), dtype=np.int64)
W = np.array([idx(WT @ R[i]) for i in range(240)]); NEG = np.array([idx(-R[i]) for i in range(240)])
F_ = np.array([tick.day_sum(ROOTS[i]) for i in range(240)])
def orbit(r):
    o = [int(r)]
    while W[o[-1]] != r: o.append(int(W[o[-1]]))
    return o
cyc5 = [r for r in range(240) if len(orbit(r)) == 5 and F_[r] == -6 and all(G[r, s] == 1 for s in orbit(r)[1:])]
H5 = orbit(min(cyc5)); assert set(cyc5) == set(H5)
f3 = [r for r in range(240) if sorted(int(x) for x in G[r, H5]) == [0, 0, 1, 1, 1]]
THETA = np.array(e8.THETA, dtype=np.int64)
def EO(r):
    s, e, o = r, 0, 0
    for t in range(30):
        s = W[s]; b = int(R[s] @ CA @ THETA)
        if t % 2 == 0: e += b
        else: o += b
    return (e, o)
P = [r for r in f3 if EO(r) == (-9, 6)]; N = [r for r in f3 if EO(r) == (6, -9)]
slot = {r: tuple(sorted(k for k, h in enumerate(H5) if G[r, h] == 0)) for r in f3}
cset = {idx(R[p] - R[n]) for p in P for n in N if slot[p] == slot[n]}
assert len(P) == 10 and len(N) == 10 and len(cset) == 1
CH = next(iter(cset))
SL = list(itertools.combinations(range(5), 2))
NUC = [next(p for p in P if slot[p] == S) for S in SL] + [next(n for n in N if slot[n] == S) for S in SL]
KIND = ['P'] * 10 + ['N'] * 10; SLOT = SL + SL
def nm_(i): return KIND[i] + ''.join(str(k + 1) for k in SLOT[i])
G20 = G[np.ix_(NUC, NUC)].astype(np.int64)

say('== 0. the nucleon roots by slot (P_S, N_S; S two of the five places), and which edges can close anything')
ok = True
for i in range(20):
    for j in range(20):
        if i == j: continue
        sh = len(set(SLOT[i]) & set(SLOT[j]))
        want = (1 if sh == 1 else 0) if KIND[i] == KIND[j] else {2: 1, 1: 0, 0: -1}[sh]
        ok &= (G20[i, j] == want)
check('0 products by slot: <P_S,P_T> = <N_S,N_T> = 1 (share one place), 0 (disjoint); <P_S,N_T> = +1 (same slot), 0 (share one), -1 (disjoint)', ok)
# edge classes, unsigned: 0..4 place, 5..14 mover, 15 changer, 16 anything else
cls = np.full(240, 16, dtype=np.int64); CLN = {}
for m_, h in enumerate(H5): cls[h] = cls[NEG[h]] = m_; CLN[m_] = 'place h%d' % (m_ + 1)
k_ = 5
for i, j in SL:
    r = idx(R[H5[i]] - R[H5[j]]); assert r >= 0; cls[r] = cls[NEG[r]] = k_; CLN[k_] = 'mover h%d-h%d' % (i + 1, j + 1); k_ += 1
cls[CH] = cls[NEG[CH]] = 15; CLN[15] = 'changer'; CLN[16] = 'other'
perp = [r for r in range(240) if all(G[r, h] == 0 for h in H5)]; gl = [r for r in perp if r not in (CH, NEG[CH])]
def ckind(c): return 'place' if c < 5 else 'mover' if c < 15 else 'changer' if c == 15 else 'other'
PC = np.full((20, 20), 16, dtype=np.int64)       # class of the root that closes the pair
PR = np.full((20, 20), -1, dtype=np.int64)       # the root itself: a + b for a link, a - b for an exchange pair
okc = True
for i in range(20):
    for j in range(20):
        if G20[i, j] == -1:
            r = idx(R[NUC[i]] + R[NUC[j]]); PC[i, j] = cls[r]; PR[i, j] = r; okc &= cls[r] < 5
        elif G20[i, j] == 1:
            r = idx(R[NUC[i]] - R[NUC[j]]); PC[i, j] = cls[r]; PR[i, j] = r
            okc &= (5 <= cls[r] < 15) if KIND[i] == KIND[j] else (cls[r] == 15)
check('0 every link sums to a place (60 pairs), every exchange pair differs by a mover (same kind) or the changer (same slot): only 32 of the 240 edges (10 + 20 + 2) can close a three with nucleon roots; no gluon (6) and no other root (202) does',
      okc and len(gl) == 6 and all(cls[g] == 16 for g in gl), dict(C(ckind(c) for c in cls)))
Lk = (G20 == -1).astype(np.int64); Ex = (G20 == 1).astype(np.int64); np.fill_diagonal(Ex, 0)
Q = np.zeros((17, 20, 20), dtype=np.int64); X = np.zeros((17, 20, 20), dtype=np.int64)
for c in range(16):
    Q[c] = Lk * (PC == c); X[c] = Ex * (PC == c)

# blocks: sets of mutually perpendicular nucleon roots
blocks = []
def ext(cur, start):
    for i in range(start, 20):
        if all(G20[i, j] == 0 for j in cur):
            blocks.append(cur + [i]); ext(cur + [i], i + 1)
ext([], 0)
NB = len(blocks)
M = np.zeros((NB, 20), dtype=np.int64)
for b, mem in enumerate(blocks): M[b, mem] = 1
COMP = [(int(M[b, :10].sum()), int(M[b, 10:].sum())) for b in range(NB)]
BYC = collections.defaultdict(list)
for b, c in enumerate(COMP): BYC[c].append(b)
check('0 blocks (all products 0): 259 non-empty; by (protons, neutrons): (1,0) 10, (0,1) 10, (2,0) 15, (0,2) 15, (1,1) 60, (2,1) 60, (1,2) 60, (2,2) 30 closed fours; none larger',
      {c: len(v) for c, v in BYC.items()} == {(1, 0): 10, (0, 1): 10, (2, 0): 15, (0, 2): 15, (1, 1): 60, (2, 1): 60, (1, 2): 60, (2, 2): 30}, NB)
def bname(b): return '{' + ' '.join(nm_(i) for i in blocks[b]) + '}'
# S_5 on the nucleon roots (permuting the places); one orbit per composition
def perm_act(sg):
    return [(0 if KIND[i] == 'P' else 10) + SL.index(tuple(sorted(sg[k] for k in SLOT[i]))) for i in range(20)]
S5 = [perm_act(sg) for sg in itertools.permutations(range(5))]
assert all((G20[np.ix_(a, a)] == G20).all() for a in S5)
BIDX = {frozenset(mem): b for b, mem in enumerate(blocks)}
orb_ok = all(len({BIDX[frozenset(a[i] for i in blocks[v[0]])] for a in S5}) == len(v) for v in BYC.values())
check('0 under S_5 (the places permuted) the blocks of one composition are one orbit: the first block of each composition is its representative', orb_ok)
REP = {c: v[0] for c, v in BYC.items()}
POW = np.array([1 << i for i in range(20)], dtype=np.int64)
BM = M @ POW
Lm = M @ Lk @ M.T; Em = M @ Ex @ M.T; Dm = M @ M.T
CLa = np.stack([M @ Q[c] @ M.T for c in range(17)], axis=2)      # [B, B', class]
CEa = np.stack([M @ X[c] @ M.T for c in range(17)], axis=2)
COV = np.stack([(M * POW) @ (((Q[c] + X[c]) @ M.T) > 0) for c in range(17)], axis=2)   # members of B closed with B' by class

# ================================================================ 1. the fifth root beside a closed four; the table for two pixels
say('\n== A1. a closed four in pixel 0 and k more nucleon roots in the neighbouring pixel x + r')
F0 = REP[(2, 2)]; Fm = blocks[F0]
hF = [m_ for m_ in range(5) if all(m_ not in SLOT[i] for i in Fm)][0]
say('   the four: %s, about the place h%d (its sum is 2 h%d: %s)' % (bname(F0), hF + 1, hF + 1, bool((R[[NUC[i] for i in Fm]].sum(axis=0) == 2 * R[H5[hF]]).all())))
sums = C(); prof = C()
for b in range(20):
    x = [int(G20[b, a]) for a in Fm]; sums[sum(x)] += 1
    prof[(sum(1 for v in x if v == -1), sum(1 for v in x if v == 1), sum(1 for v in x if v == 2))] += 1
check('A1 for every nucleon root b: sum over the four of <b,a> = 2<b,h> is 0 or 2, so a root linked to a member has an exchange pair with another; the fifth root is (L,E,D) = (1,3,0) 4 roots, (1,1,0) 8, (0,2,0) 4, (0,0,1) 4 (the four itself, next pixel)',
      set(sums) <= {0, 2} and prof == C({(1, 3, 0): 4, (1, 1, 0): 8, (0, 2, 0): 4, (0, 0, 1): 4}) and all(int(G20[b, Fm].sum()) == 2 * int(G[NUC[b], H5[hF]]) for b in range(20)), dict(prof))
# closures one edge can make with the four
maxc = {}
for c in range(16):
    partners = [b for b in range(20) if any(Q[c][a, b] or X[c][a, b] for a in Fm)]
    npairs = int(sum(Q[c][a, b] + X[c][a, b] for a in Fm for b in range(20)))
    maxc[c] = (npairs, sorted(nm_(b) for b in partners))
flip = sorted(nm_((i + 10) % 20) for i in Fm)
inside = [5 + SL.index(S) for S in SL if hF not in S and not any(SLOT[i] == S for i in Fm)]      # the two movers between places of the four that are not its slots
four_edges = [15, hF] + inside
check('A1 pairs one edge can close with the four: 4 for the changer, for the four\'s own place and for the two movers between its places that are not its slots (the partners are each time the kind-flipped four: its 4 links and 12 exchange pairs with the four lie on these four edges), 2 for every other mover and place  [predicted: only the changer and the own place: FAILED for the two movers]',
      all(maxc[c][0] == 4 and maxc[c][1] == flip for c in four_edges) and all(maxc[c][0] == 2 for c in range(16) if c not in four_edges),
      {CLN[c]: v[0] for c, v in maxc.items()})
def signed_types(B0, B1, r):
    """counts of a + b = r, a + b = -r, a - b = r, a - b = -r for a in B0 (pixel x), b in B1 (pixel x + r)."""
    t = [0, 0, 0, 0]
    for a in blocks[B0]:
        for b in blocks[B1]:
            if PR[a, b] < 0: continue
            if G20[a, b] == -1: t[0 if PR[a, b] == r else 1 if PR[a, b] == NEG[r] else 0] += (PR[a, b] in (r, NEG[r])) and 1 or 0
            else: t[2 if PR[a, b] == r else 3] += (PR[a, b] in (r, NEG[r])) and 1 or 0
    return tuple(t)
def one_root(c): return next(r for r in range(240) if cls[r] == c)
say('   outside (dZ,dN) | nuclide | sets X | (L,E,D): how many X | most closures C by one edge [edge kinds] | best C - E = CL - U [edge kinds; example] | best C - U (exchange on the edge forgiven) [edge kinds; example]')
TAB2 = {}
NAMES = {(0, 1): 'He-5', (1, 0): 'Li-5', (0, 2): 'He-6', (1, 1): 'Li-6', (2, 0): 'Be-6', (1, 2): 'Li-7', (2, 1): 'Be-7', (2, 2): 'Be-8'}
for comp in [(0, 1), (1, 0), (0, 2), (1, 1), (2, 0), (1, 2), (2, 1), (2, 2)]:
    Xs = BYC[comp]
    led = C((int(Lm[F0, x]), int(Em[F0, x]), int(Dm[F0, x])) for x in Xs)
    Cc = CLa[F0, Xs, :] + CEa[F0, Xs, :]                               # [X, class]
    U = Em[F0, Xs][:, None] - CEa[F0, Xs, :]
    s1 = CLa[F0, Xs, :] - U; s2 = Cc - U
    def where(arr, val):
        ii = np.argwhere(arr == val); kinds = sorted({ckind(int(c)) for _, c in ii})
        x, c = ii[0]; r = one_root(int(c))
        ex = '%s edge %s: L %d E %d D %d CL %d CE %d' % (bname(Xs[x]), CLN[int(c)], Lm[F0, Xs[x]], Em[F0, Xs[x]], Dm[F0, Xs[x]], CLa[F0, Xs[x], c], CEa[F0, Xs[x], c])
        return kinds, ex, len(ii)
    mC = int(Cc.max()); kC, eC, nC = where(Cc, mC)
    m1 = int(s1.max()); k1, e1, n1 = where(s1, m1)
    m2 = int(s2.max()); k2, e2, n2 = where(s2, m2)
    profiles = len({(int(Lm[F0, x]), int(Em[F0, x]), int(Dm[F0, x]), int(CLa[F0, x, c]), int(CEa[F0, x, c])) for x in Xs for c in range(17)})
    say('   %s | %s | %d | %s | C = %d %s (%d cases) | %d %s (%d; %s) | %d %s (%d; %s) | distinct (L,E,D,CL,CE): %d' % (comp, NAMES[comp], len(Xs), dict(sorted(led.items())), mC, kC, nC, m1, k1, n1, e1, m2, k2, n2, e2, profiles))
    TAB2[str(comp)] = dict(sets=len(Xs), LED={str(k): v for k, v in led.items()}, maxC=mC, maxC_kinds=kC, best_C_minus_E=m1, best_kinds=k1, best_C_minus_U=m2, best2_kinds=k2, example=e2)
RES['two_pixel_table'] = TAB2
say('   not possible on two pixels (a pixel holds at most two of a kind): outside (0,3) He-7, (0,4) He-8, (1,3) Li-8, (3,1) B-8, (3,0) B-7, (4,0) C-8: these need a third pixel')
# the signed forms of the closures for lithium-6's best
x6 = BIDX[frozenset([SL.index((0, 4)), 10 + SL.index((3, 4))])] if (0, 4) in SL else None
for c in range(16):
    for x in BYC[(1, 1)]:
        if CEa[F0, x, c] == 2 and Em[F0, x] == 2 and Dm[F0, x] == 0:
            rr = [r for r in range(240) if cls[r] == c]
            say('   Li-6 with both exchange pairs on one edge: %s, edge %s; signed (a+b=r, a+b=-r, a-b=r, a-b=-r) for r and -r: %s %s  [a - b = r: the two members END at the same pixel, x + a = (x + r) + b]' % (
                bname(x), CLN[c], signed_types(F0, x, rr[0]), signed_types(F0, x, rr[1])))
            break
    else: continue
    break

# ================================================================ 2. clusters on m mutually adjacent pixels
say('\n== A2. clusters on the fewest pixels, m = max(ceil(Z/2), ceil(N/2)); edges r_ij with r_ij + r_jk = r_ik')
def edge_tuples(m):
    """unique tuples of edge classes (pairs i<j in itertools order) over all m mutually adjacent pixels at a pixel."""
    pairs = list(itertools.combinations(range(m), 2)); out = set(); cnt = 0
    def rec(rs):
        nonlocal cnt
        if len(rs) == m - 1:
            cnt += 1
            t = []
            for i, j in pairs:
                if i == 0: t.append(int(cls[rs[j - 1]]))
                else:
                    d = idx(R[rs[j - 1]] - R[rs[i - 1]]); assert d >= 0
                    t.append(int(cls[d]))
            out.add(tuple(t)); return
        for r in range(240):
            if all(G[r, s] == 1 for s in rs): rec(rs + [r])
    rec([])
    return np.array(sorted(out), dtype=np.int64), cnt
UT = {}
for m in (2, 3, 4):
    UT[m], cnt = edge_tuples(m)
    say('   m = %d: %d ordered sets of edges at a pixel, %d distinct tuples of edge classes' % (m, cnt, len(UT[m])))
tri_kinds = C(tuple(sorted(ckind(c) for c in t)) for t in UT[3])
say('   triangles of pixels by the kinds of their three edges:', dict(tri_kinds))
RES['edge_tuples'] = {m: len(UT[m]) for m in UT}; RES['triangle_kinds'] = {str(k): v for k, v in tri_kinds.items()}

FEAT = ['E=0', 'U=0', 'D=0', 'CL>=1', 'CE>=1', 'every pixel pair closed', 'every member closed', 'L>U', 'CL>U', 'all links closed']
def evaluate(fixed, last, m):
    """fixed: block ids of pixels 0..m-2; last: array of block ids for pixel m-1.  Returns codes [len(last), n_tuples], C - E, C."""
    ut = UT[m]; pairs = list(itertools.combinations(range(m), 2)); nl = len(last); nu = len(ut)
    L = np.zeros((nl, 1), dtype=np.int64); E = np.zeros((nl, 1), dtype=np.int64); D = np.zeros((nl, 1), dtype=np.int64)
    CLt = np.zeros((nl, nu), dtype=np.int64); CEt = np.zeros((nl, nu), dtype=np.int64)
    pairall = np.ones((nl, nu), dtype=bool)
    cov = [np.zeros((1, nu), dtype=np.int64) for _ in range(m - 1)] + [np.zeros((nl, nu), dtype=np.int64)]
    for p, (i, j) in enumerate(pairs):
        cc = ut[:, p]
        if j < m - 1:
            bi, bj = fixed[i], fixed[j]
            L = L + Lm[bi, bj]; E = E + Em[bi, bj]; D = D + Dm[bi, bj]
            cl = CLa[bi, bj, cc][None, :]; ce = CEa[bi, bj, cc][None, :]
            cov[i] = cov[i] | COV[bi, bj, cc][None, :]; cov[j] = cov[j] | COV[bj, bi, cc][None, :]
        else:
            bi = fixed[i]
            L = L + Lm[bi, last][:, None]; E = E + Em[bi, last][:, None]; D = D + Dm[bi, last][:, None]
            cl = CLa[bi, last][:, cc]; ce = CEa[bi, last][:, cc]
            cov[i] = cov[i] | COV[bi, last][:, cc]; cov[j] = cov[j] | COV[last, bi][:, cc]
        CLt = CLt + cl; CEt = CEt + ce; pairall = pairall & ((cl + ce) >= 1)
    memall = np.ones((nl, nu), dtype=bool)
    for i in range(m - 1): memall = memall & (cov[i] == BM[fixed[i]])
    memall = memall & (cov[m - 1] == BM[last][:, None])
    U = E - CEt
    code = ((E == 0) * 1 + (U == 0) * 2 + (D == 0) * 4 + (CLt >= 1) * 8 + (CEt >= 1) * 16 + pairall * 32 + memall * 64 + (L > U) * 128 + (CLt > U) * 256 + ((L == CLt) & (L >= 1)) * 512)
    return code, CLt - U, CLt + CEt, CLt + CEt - U
def splits(Z, Nn, m):
    comps = [c for c in BYC]
    out = set()
    def rec(pre, z, n):
        if len(pre) == m:
            if z == 0 and n == 0: out.add(tuple(sorted(pre, reverse=True)))
            return
        for c in comps:
            if c[0] <= z and c[1] <= n: rec(pre + [c], z - c[0], n - c[1])
    rec([], Z, Nn)
    return sorted(out, reverse=True)
CL_CACHE = {}
def cluster_sets(Z, Nn):
    """for Z <= N: m and, per family, the set of feature codes, best C - E, most closures, best C - U, with one example each."""
    key = (Z, Nn)
    if key in CL_CACHE: return CL_CACHE[key]
    m = max((Z + 1) // 2, (Nn + 1) // 2)
    if m <= 1:
        r = dict(m=1, exists=(Z, Nn) in BYC); CL_CACHE[key] = r; return r
    fam = {'general': dict(V=set(), best=None, maxC=None, best2=None, n=0), 'four': dict(V=set(), best=None, maxC=None, best2=None, n=0)}
    for sp in splits(Z, Nn, m):
        b0 = REP[sp[0]]
        mids = [BYC[c] for c in sp[1:-1]]; last = np.array(BYC[sp[-1]], dtype=np.int64)
        for mid in itertools.product(*mids):
            fixed = [b0] + list(mid)
            code, s1, cc, s2 = evaluate(fixed, last, m)
            V = set(int(v) for v in np.unique(code))
            fams = ['general'] + (['four'] if (sp[0] == (2, 2) or Z < 2 or Nn < 2) else [])
            for f in fams:
                d = fam[f]; d['V'] |= V; d['n'] += code.size
                for nme, arr in (('best', s1), ('maxC', cc), ('best2', s2)):
                    v = int(arr.max())
                    if d[nme] is None or v > d[nme][0]:
                        li, ui = np.unravel_index(int(arr.argmax()), arr.shape)
                        d[nme] = (v, ' | '.join(bname(b) for b in fixed + [int(last[li])]), [CLN[int(c)] for c in UT[m][ui]])
    r = dict(m=m, fam=fam); CL_CACHE[key] = r; return r

KDEF = {'K1': lambda c: (c & 1) and (c & 24), 'K2': lambda c: (c & 2) and (c & 24), 'K3': lambda c: c & 256, 'K4': lambda c: (c & 2) and (c & 32),
        'K5': lambda c: (c & 2) and (c & 64), 'K6': lambda c: c & 128, 'K7': lambda c: (c & 2) and (c & 4) and (c & 24),
        'K8': lambda c: (c & 2) and (c & 4) and (c & 64), 'K9': lambda c: (c & 1) and (c & 4) and (c & 24)}
KTXT = {'K1': 'E = 0 and a closure (the brief\'s)', 'K2': 'every exchange pair on the edge, a closure', 'K3': 'CL > U', 'K4': 'U = 0, every pixel pair closed',
        'K5': 'U = 0, every member closed', 'K6': 'L > U', 'K7': 'K2, no root twice', 'K8': 'K5, no root twice', 'K9': 'K1, no root twice'}
def decode(c): return ', '.join(f for i, f in enumerate(FEAT) if c >> i & 1) or '(none)'
def predict(k, K, family):
    Z, Nn = min(k), max(k); r = cluster_sets(Z, Nn)
    if r['m'] == 1: return bool(r['exists'])
    return any(KDEF[K](c) for c in r['fam'][family]['V'])

# ================================================================ 3. the measured side (loader of run 2174)
GS = {}
for row in csv.DictReader(open(os.path.join(ROOT, 'registry/data/iaea_ground_states.csv'))):
    GS[(int(row['z']), int(row['n']))] = row
LV = collections.defaultdict(list)
for row in csv.DictReader(open(os.path.join(ROOT, 'registry/data/iaea_levels.csv'))):
    if int(row['z']) <= 20: LV[(int(row['z']), int(row['n']))].append(row)
SYM = {k: v['symbol'] for k, v in GS.items()}
def nm(k): return '%s-%d' % (SYM.get(k, '?'), k[0] + k[1])
def fl(x):
    try: return float(x)
    except Exception: return None
def Btot(k):
    if k[0] == 0 or k[1] == 0: return 0.0
    g = GS.get(k)
    if g is None or fl(g['binding']) is None: return None
    return fl(g['binding']) * (k[0] + k[1])
def threshold(k):
    B = Btot(k); best = None
    if B is None: return None
    for z1 in range(0, k[0] + 1):
        for n1 in range(0, k[1] + 1):
            a1 = z1 + n1
            if a1 == 0 or a1 == k[0] + k[1] or (z1, n1) > (k[0] - z1, k[1] - n1): continue
            b1, b2 = Btot((z1, n1)), Btot((k[0] - z1, k[1] - n1))
            if b1 is None or b2 is None: continue
            t = B - b1 - b2
            if best is None or t < best: best = t
    return best
def measured_bound(k):
    if k in ((0, 1), (1, 0)): return True
    t = threshold(k)
    return t is not None and t > 0
keys = [k for k in sorted(GS, key=lambda k: (k[0] + k[1], k[0])) if 1 <= k[0] + k[1] <= 8 and k[0] <= 10 and k[1] <= 10 and threshold(k) is not None or k in ((0, 1), (1, 0))]
keys = [k for k in keys if k[0] + k[1] <= 8]
MB = {k: measured_bound(k) for k in keys}
alpha = [(6, 6), (8, 8)]
for k in alpha: MB[k] = measured_bound(k)
check('C the measured table of run 2174 reloaded: 27 nuclides with A <= 8, 13 bound (n, p, d, t, He-3, He-4, He-6, Li-6, Li-7, Be-7, He-8, Li-8, B-8), A = 5 and Be-8 unbound; C-12 and O-16 bound',
      len(keys) == 27 and sum(MB[k] for k in keys) == 13 and not MB[(2, 3)] and not MB[(3, 2)] and not MB[(4, 4)] and MB[(6, 6)] and MB[(8, 8)],
      (len(keys), [nm(k) for k in keys if MB[k]]))

# ================================================================ 4. clusters of every nuclide; C-12 and O-16
t1 = time.time()
canon = sorted({(min(k), max(k)) for k in keys + [(6, 6)]}, key=lambda k: (sum(k), k))
say('   (Z,N) with Z <= N | pixels | family: clusters x edge tuples looked at, feature vectors met, best C - E [example], most closures, best C - U')
for k in canon:
    r = cluster_sets(*k)
    if r['m'] == 1:
        say('   %s: one pixel; a block exists: %s' % (k, r['exists'])); continue
    for f in ('four', 'general'):
        d = r['fam'][f]
        if d['n'] == 0: say('   %s m=%d %s: no cluster' % (k, r['m'], f)); continue
        say('   %s m=%d %-7s: %d looked at, %d vectors | best C-E %d [%s ; edges %s] | most C %d | best C-U %d [%s ; edges %s]' % (
            k, r['m'], f, d['n'], len(d['V']), d['best'][0], d['best'][1], d['best'][2], d['maxC'][0], d['best2'][0], d['best2'][1], d['best2'][2]))
        RES['cluster_%d_%d_%s' % (k[0], k[1], f)] = dict(m=r['m'], n=d['n'], vectors=sorted(d['V']), best=d['best'], maxC=d['maxC'], best2=d['best2'])
say('   (time %.0f s)' % (time.time() - t1))
# O-16: four fours on a tetrahedron of pixels
t1 = time.time()
fours = BYC[(2, 2)]; V16 = set(); b16 = None; c16 = None; b216 = None; n16 = 0
last = np.array(fours, dtype=np.int64)
for b1 in fours:
    for b2 in fours:
        if b2 < b1: continue
        code, s1, cc, s2 = evaluate([F0, b1, b2], last, 4)
        V16 |= set(int(v) for v in np.unique(code)); n16 += code.size
        for tag, arr in (('b', s1), ('c', cc), ('b2', s2)):
            v = int(arr.max())
            cur = {'b': b16, 'c': c16, 'b2': b216}[tag]
            if cur is None or v > cur[0]:
                li, ui = np.unravel_index(int(arr.argmax()), arr.shape)
                val = (v, ' | '.join(bname(b) for b in [F0, b1, b2, int(last[li])]), [CLN[int(c)] for c in UT[4][ui]])
                if tag == 'b': b16 = val
                elif tag == 'c': c16 = val
                else: b216 = val
CL_CACHE[(8, 8)] = dict(m=4, fam={'four': dict(V=V16, best=b16, maxC=c16, best2=b216, n=n16), 'general': dict(V=V16, best=b16, maxC=c16, best2=b216, n=n16)})
say('   (8, 8) m=4 four fours: %d looked at, %d vectors | best C-E %d [%s ; %s] | most C %d | best C-U %d [%s ; %s]  (time %.0f s)' % (
    n16, len(V16), b16[0], b16[1], b16[2], c16[0], b216[0], b216[1], b216[2], time.time() - t1))
RES['cluster_8_8'] = dict(n=n16, vectors=sorted(V16), best=b16, maxC=c16, best2=b216)

say('\n== A3. two, three, four closed fours: what the triangle and the tetrahedron of pixels add')
def Vof(k, f='four'): return CL_CACHE[k]['fam'][f]['V']
for a, b in (((4, 4), (6, 6)), ((6, 6), (8, 8))):
    cluster_sets(*a) if a != (8, 8) else None
    new = sorted(Vof(b) - Vof(a)); lost = sorted(Vof(a) - Vof(b))
    say('   feature vectors of %s not met by %s: %d' % (b, a, len(new)))
    for c in new[:12]: say('        ' + decode(c))
    say('   feature vectors of %s not met by %s: %d %s' % (a, b, len(lost), [decode(c) for c in lost[:6]]))
    RES['new_%d_over_%d' % (sum(b), sum(a))] = [decode(c) for c in new]
for k in ((4, 4), (6, 6), (8, 8)):
    d = CL_CACHE[k]['fam']['four']; npair = {2: 1, 3: 3, 4: 6}[CL_CACHE[k]['m']]
    say('   %s: pixel pairs %d | best C - E = %d (per pair %s) | most closures %d (per pair %s) | best C - U = %d (per pair %s)' % (
        k, npair, d['best'][0], Fr(d['best'][0], npair), d['maxC'][0], Fr(d['maxC'][0], npair), d['best2'][0], Fr(d['best2'][0], npair)))
    RES['fours_%d' % sum(k)] = dict(pairs=npair, best=d['best'][0], maxC=d['maxC'][0], best2=d['best2'][0])
# pairs of fours: all (L, E, D, most closures) classes
pf = C()
for b in fours:
    cc = CLa[F0, b, :] + CEa[F0, b, :]
    pf[(int(Lm[F0, b]), int(Em[F0, b]), int(Dm[F0, b]), int(cc.max()), tuple(sorted({ckind(int(c)) for c in np.nonzero(cc == cc.max())[0]})) if cc.max() else ())] += 1
say('   a four against the 30 fours (itself included): (L, E, D, most closures by one edge, by which kinds): how many')
for kk, v in sorted(pf.items()): say('        %s: %d' % (kk, v))
RES['four_vs_fours'] = {str(k): v for k, v in pf.items()}

# ================================================================ 5. the score
say('\n== C. the score: class (bound / unbound) for the 27 nuclides with A <= 8 and C-12, O-16')
allk = keys + alpha
KS = list(KDEF)
def base(k): return (k[0], k[1]) in BYC
hdr = '   %-6s %2s %5s %5s | ' % ('', 'm', 'meas', 'R12') + ' '.join('%-3s' % K for K in KS) + ' | ' + ' '.join('%-3s' % K for K in KS)
say('   columns: measured; R12 (run 2174, one E8); K1..K9 four-first; K1..K9 general.  b = bound, . = unbound')
say(hdr)
PRED = {}
for k in allk:
    r = CL_CACHE.get((min(k), max(k))) or cluster_sets(min(k), max(k))
    row = []
    for f in ('four', 'general'):
        for K in KS:
            PRED[(k, K, f)] = predict(k, K, f) if k != (8, 8) else any(KDEF[K](c) for c in V16)
    say('   %-6s %2d %5s %5s | ' % (nm(k), r['m'], 'b' if MB[k] else '.', 'b' if base(k) else '.') + ' '.join('%-3s' % ('b' if PRED[(k, K, 'four')] else '.') for K in KS) + ' | ' + ' '.join('%-3s' % ('b' if PRED[(k, K, 'general')] else '.') for K in KS))
say('\n   criterion (family): hits of 27 (A <= 8) | hits of 29 | He-5, Li-5 | Be-8 | lithium (Li-6, Li-7, Li-8) | misses')
def line(name, pf_):
    h27 = sum(pf_(k) == MB[k] for k in keys); h29 = sum(pf_(k) == MB[k] for k in allk)
    miss = ['%s(%s)' % (nm(k), 'b' if pf_(k) else '.') for k in allk if pf_(k) != MB[k]]
    say('   %-44s: %2d/27 | %2d/29 | %s | %s | %s | %s' % (name, h27, h29, 'unbound' if not pf_((2, 3)) and not pf_((3, 2)) else 'BOUND', 'unbound' if not pf_((4, 4)) else 'BOUND',
        ''.join('b' if pf_(k) else '.' for k in ((3, 3), (3, 4), (3, 5))), ' '.join(miss)))
    RES['score_' + name] = dict(h27=h27, h29=h29, misses=miss, A5=bool(pf_((2, 3))), Be8=bool(pf_((4, 4))), Li=[bool(pf_(k)) for k in ((3, 3), (3, 4), (3, 5))])
line('R12 baseline (run 2174: one E8, all products 0)', base)
line('all bound', lambda k: True); line('all unbound', lambda k: False)
for f in ('four', 'general'):
    for K in KS: line('%s %s: %s' % (K, f, KTXT[K]), lambda k, K=K, f=f: PRED[(k, K, f)])

# feature search (post hoc; a guide)
say('\n   GUIDE (post hoc): is there ANY rule \'a cluster with this feature vector exists\' that separates?  A vector is a witness for a bound nuclide if no unbound nuclide on two or more pixels meets it')
for f in ('four', 'general'):
    for drop_mirror in (False, True):
        unb = [k for k in allk if not MB[k] and CL_CACHE[(min(k), max(k))]['m'] > 1]
        if drop_mirror: unb = [k for k in unb if not MB.get((k[1], k[0]), False)]
        bad = set().union(*[Vof((min(k), max(k)), f) for k in unb])
        outl = []
        for k in allk:
            if not MB[k] or CL_CACHE[(min(k), max(k))]['m'] == 1: continue
            w = sorted(Vof((min(k), max(k)), f) - bad)
            outl.append('%s %d' % (nm(k), len(w)))
            RES['witness_%s_%s_%s' % (f, drop_mirror, nm(k))] = [decode(c) for c in w]
        say('   %s%s: witnesses per bound nuclide: %s' % (f, ' (mirror conflicts He-6/Be-6, He-8/C-8 set aside)' if drop_mirror else '', ', '.join(outl)))
        if drop_mirror:
            for k in ((3, 3), (3, 4), (3, 5), (2, 4), (2, 6), (6, 6), (8, 8)):
                w = sorted(Vof(k, f) - bad)
                if w: say('        %s e.g.: %s' % (nm(k), ' || '.join(decode(c) for c in w[:3])))
# what A = 5 has that lithium has, plainly
for f in ('four', 'general'):
    v5 = Vof((2, 3), f); v6 = Vof((3, 3), f); v7 = Vof((3, 4), f); v8 = Vof((4, 4), f)
    say('   %s: vectors He-5 %d, Li-6 %d, Li-7 %d, Be-8 %d; Li-6 not in He-5: %d; Li-6 not in (He-5 or Be-8): %d; Li-7 not in (He-5 or Be-8): %d' % (
        f, len(v5), len(v6), len(v7), len(v8), len(v6 - v5), len(v6 - v5 - v8), len(v7 - v5 - v8)))
    for c in sorted(v6 - v5 - v8)[:6]: say('        Li-6 only: ' + decode(c))
    for c in sorted(v7 - v5 - v8)[:6]: say('        Li-7 only: ' + decode(c))

# ================================================================ 6. B: the second holon at E17
say('\n== B. E17: a closed four on the links (phi) and further members in the second holon E8\' = r(E8\'\')')
def q(a, b): return int(a @ b) - int(a.sum()) * int(b.sum())
J6 = [r for r in range(240) if all(G[r, h] == 1 for h in H5)]
eights = [H5 + list(T_) for T_ in itertools.combinations(J6, 3) if all(G[a, b] == 1 for a, b in itertools.combinations(T_, 2))]
assert len(eights) == 2
Eh = eights[0]
PRj = G[:, Eh]                                   # <x, h_j>, 240 x 8
Ssum = PRj.sum(axis=1)
PH9 = np.concatenate([9 * PRj - Ssum[:, None], -Ssum[:, None]], axis=1)      # 9 * phi(x), integer; origin -> link 9
check('B phi (run 2168) in integers: 9 phi(x) has q-products 81 <x,y> with all 240 (an isometry onto the edges and triangles of the nine links); nucleon roots are triangles: a proton +(the three places of the five outside its slot), a neutron -(origin, the two places of its slot)  [kinds the other way round in the by-hand guess: a slip]',
      all(q(PH9[i], PH9[j]) == 81 * int(G[i, j]) for i in range(0, 240, 11) for j in range(240))
      and all(sorted(PH9[NUC[i]].tolist()) == [-3] * 6 + [6] * 3 and all(PH9[NUC[i]][s] == 6 for s in range(5) if s not in SLOT[i]) for i in range(10))
      and all(sorted(PH9[NUC[i]].tolist()) == [-6] * 3 + [3] * 6 and PH9[NUC[i]][8] == -6 and all(PH9[NUC[i]][s] == -6 for s in SLOT[i]) for i in range(10, 20)))
ST = [s for s in itertools.combinations(range(9), 4)]
SM = np.zeros((126, 9), dtype=np.int64)
for si, s in enumerate(ST): SM[si, list(s)] = 1
ST0 = np.array([s[0] for s in ST])
def stage_tests(V9):
    """V9: n x 9 integers (9 x the vector).  Returns rest (n x 126 bool), m2*243/4 at rest = (3 a + B)^2, timelike (n x 126)."""
    B = V9 @ (1 - SM).T                                           # sum outside the stage
    eq = np.ones((len(V9), 126), dtype=bool)
    for si, s in enumerate(ST):
        eq[:, si] = (V9[:, s[0]] == V9[:, s[1]]) & (V9[:, s[1]] == V9[:, s[2]]) & (V9[:, s[2]] == V9[:, s[3]])
    f3_ = 3 * V9[:, ST0] + B                                      # 27 f for the first link of the stage
    F3 = 3 * (V9 @ SM.T) + 4 * B                                  # 27 T
    sq = np.zeros((len(V9), 126), dtype=np.int64)
    for si, s in enumerate(ST):
        ff = 3 * V9[:, list(s)] + B[:, si][:, None]; sq[:, si] = (ff * ff).sum(axis=1)
    m2 = F3 * F3 - sq                                             # 729 m^2
    return eq & (f3_ != 0), f3_, m2 > 0, m2
rt, f3t, tl, m2t = stage_tests(PH9[NUC])
check('B check against run 2168: each nucleon triangle is at rest in 15 stages with m^2 = 4/27 and is time-like nowhere else', (rt.sum(axis=1) == 15).all() and (tl.sum(axis=1) == 15).all() and {Fr(int(v), 729) for v in m2t[rt]} == {Fr(4, 27)})
foursum = np.array([PH9[[NUC[i] for i in blocks[b]]].sum(axis=0) for b in fours])
rf, _, tlf, _ = stage_tests(foursum)
allrest4 = [int(np.logical_and.reduce(rt[blocks[b]], axis=0).sum()) for b in fours]
check('B check against run 2168: a closed four\'s sum is a doubled edge 2(n_k - n_9), at rest (and time-like) in 0 of 126 stages; its four members rest together in 0 stages: so NO cluster holding a four has all members at rest in one stage, whatever is added',
      rf.sum() == 0 and tlf.sum() == 0 and set(allrest4) == {0} and all(sorted(v.tolist()) == [-18] + [0] * 7 + [18] for v in foursum))
CLASSES = {'both of the five': (0, 1), 'one of the five, one added': (0, 5), 'one of the five and the origin': (0, 8), 'both added': (5, 6), 'one added and the origin': (5, 8)}
third = Fr(1, 3)
BRES = {}
for cname, (mi, mj) in CLASSES.items():
    d0 = np.ones(9, dtype=np.int64); d0[[mi, mj]] = -2
    tt = 3 * np.ones(9, dtype=np.int64); tt[[mi, mj]] = -5
    def mir(V9):
        V9 = np.atleast_2d(V9); qq = V9 @ d0 - V9.sum(axis=1) * int(d0.sum())
        assert (qq % 3 == 0).all()
        return V9 - (qq // 3)[:, None] * d0[None, :]
    E1 = mir(PH9)                                                  # 9 x roots of E8'
    lev = E1.sum(axis=1) // 9
    okE = (E1 % 9 == 0).all() and all(q(v, tt) == 0 for v in E1) and all(q(v, v) == 162 for v in E1) and C(abs(int(l)) for l in lev) == C({0: 44, 1: 84, 2: 70, 3: 28, 4: 14})
    MU = E1[NUC]                                                   # the nucleon roots of the second holon
    levn = C((KIND[i], int(lev[NUC[i]])) for i in range(20))
    # products first holon (triangles) x second holon
    prod_all = C()
    for i in range(240):
        if PH9[i].max() % 9 == 0 and PH9[i].min() % 9 == 0: continue          # edges skipped: triangles only
        for j in range(240): prod_all[(abs(int(lev[j])), Fr(q(PH9[i], E1[j]), 81))] += 1
    # sums of norm 2
    sums2 = C()
    for i in range(240):
        tri = not (PH9[i] % 9 == 0).all()
        if not tri: continue
        for j in range(240):
            if q(PH9[i], E1[j]) == -81:
                s = PH9[i] + E1[j]
                sums2[('level %d' % abs(int(lev[j])), 'integral' if (s % 9 == 0).all() else 'thirds', 'in E8\'\'' if s.sum() == 0 else 'not N-perp', 'in E8\'' if q(s, tt) == 0 else 'not t-perp')] += 1
    # nucleon x mirrored nucleon
    rel = C()
    for i in range(20):
        for j in range(20):
            g = int(G20[i, j]); rel[({2: 'same root', 1: 'exchange pair', 0: 'perpendicular', -1: 'link'}[g], Fr(q(PH9[NUC[i]], MU[j]), 81))] += 1
    # stages: the mirrored nucleons alone, the mirrored four alone
    rm, fm_, tlm, m2m = stage_tests(MU)
    mu_rest = C((KIND[i], int(lev[NUC[i]]), int(rm[i].sum()), str(sorted({Fr(int(v), 729) for v in m2m[i][rm[i]]})), int(tlm[i].sum())) for i in range(20))
    mf = mir(foursum); rmf, _, tlmf, m2mf = stage_tests(mf)
    mfour = C((int(rmf[b].sum()), str(sorted({Fr(int(v), 729) for v in m2mf[b][rmf[b]]})), int(tlmf[b].sum())) for b in range(30))
    # clusters: phi(four) + mu(X)
    tab = {}
    foursnothing = (foursum @ SM.T == 0) & np.array([[len({int(foursum[b][x]) for x in s}) == 1 for s in ST] for b in range(30)])   # four projects to nothing
    for comp in [(0, 1), (1, 0), (0, 2), (1, 1), (2, 0), (1, 2), (2, 1), (2, 2)]:
        Xs = BYC[comp]
        XS = np.array([MU[blocks[x]].sum(axis=0) for x in Xs])
        XP = np.array([PH9[[NUC[i] for i in blocks[x]]].sum(axis=0) for x in Xs])
        V = (foursum[:, None, :] + XS[None, :, :]).reshape(-1, 9)
        rr, ff, tl_, m2_ = stage_tests(V)
        nrest = rr.sum(axis=1)
        V0 = (foursum[:, None, :] + XP[None, :, :]).reshape(-1, 9)
        r0, _, tl0, _ = stage_tests(V0)
        # shared roots between F and X are allowed (two holons); also the count without them
        disj = np.array([[int(Dm[fb, x]) == 0 for x in Xs] for fb in fours]).reshape(-1)
        m2s = C(str(Fr(int(v), 729)) for v in m2_[rr])
        tab[comp] = dict(n=len(V), with_rest=int((nrest > 0).sum()), max_rest=int(nrest.max()), dist=dict(sorted(C(int(v) for v in nrest).items())), m2=dict(m2s),
                         timelike_max=int(tl_.sum(axis=1).max()), first_holon_only_with_rest=int((r0.sum(axis=1) > 0).sum()), first_holon_only_disjoint_with_rest=int(((r0.sum(axis=1) > 0) & disj).sum()),
                         first_only_timelike=int((tl0.sum(axis=1) > 0).sum()))
    # one extra root of E8' of any level beside the four
    V = (foursum[:, None, :] + E1[None, :, :]).reshape(-1, 9); rr, _, tl_, m2_ = stage_tests(V)
    levrep = np.tile(np.abs(lev), 30)
    one = {int(l): (int((rr.sum(axis=1)[levrep == l] > 0).sum()), int((levrep == l).sum()), int(rr.sum(axis=1)[levrep == l].max()), sorted({str(Fr(int(v), 729)) for v in m2_[rr & (levrep == l)[:, None]]})) for l in range(5)}
    BRES[cname] = dict(okE=bool(okE), levn=dict(levn), prod=prod_all, sums2=sums2, rel=rel, mu_rest=mu_rest, mfour=mfour, tab=tab, one=one)
    say('\n   -- marked pair of links (%d, %d): %s' % (mi + 1, mj + 1, cname))
    check('B [%s] the mirror r in d_0 carries the 240 edges and triangles onto 240 integer vectors of norm 2 orthogonal to t, levels 44, 84, 70, 28, 14 (E8\')' % cname, okE)
    say('      the nucleon roots in the second holon, mu = r(phi): (kind, level): how many: %s' % dict(sorted(levn.items())))
    say('      mu alone in the 126 stages: (kind, level, stages at rest, m^2 at rest, stages time-like): how many: %s' % dict(sorted(mu_rest.items())))
    say('      a closed four of the second holon, r(phi(sum)): (stages at rest, m^2, stages time-like): how many of 30: %s' % dict(mfour))
    say('      products <phi(a), mu(b)> by the relation of a, b in one E8: %s' % {'%s %s' % k: v for k, v in sorted(rel.items(), key=lambda kv: (kv[0][0], kv[0][1]))})
    for comp, d in tab.items():
        say('      four + %s in E8\' (%s): %d clusters; sum at rest in some stage: %d (most stages %d; %s); m^2 at rest %s | all in the first holon: at rest %d (no root twice: %d), time-like somewhere %d' % (
            comp, NAMES[comp], d['n'], d['with_rest'], d['max_rest'], d['dist'], d['m2'], d['first_holon_only_with_rest'], d['first_holon_only_disjoint_with_rest'], d['first_only_timelike']))
    say('      four + ONE root of E8\' of level |A| = 0..4: (clusters with a rest stage, clusters, most stages, m^2): %s' % one)
c1 = BRES['both of the five']
say('\n   products <triangle of the links, root of E8\'> over all 168 x 240 (marked pair both of the five; the same for every pair by S_9): level: {product: count}')
byl = collections.defaultdict(dict)
for (l, p), v in sorted(c1['prod'].items()): byl[l][str(p)] = v
for l in sorted(byl): say('      |A| = %d: %s' % (l, byl[l]))
check('B <triangle, b> = (sum of b on its three links) - A/3: an integer exactly at levels 0 and +-3', all((p.denominator == 1) == (l in (0, 3)) for (l, p) in c1['prod']))
say('   pairs (triangle, root of E8\') with product -1, i.e. a sum of norm 2: (level of the root, coordinates, N-perp?, t-perp?): count')
for kk, v in sorted(c1['sums2'].items()): say('      %s: %d' % (kk, v))
check('B a triangle plus a root of E8\' is never a lattice vector of M_17 unless the root is at level 0 or +-3, and is never a root of E8\'; it is a root of E8\'\' exactly when the root of E8\' is a common one (level 0)',
      all((k[3] == 'not t-perp') and ((k[2] == 'in E8\'\'') == (k[0] == 'level 0')) and (k[1] == 'thirds') for k in c1['sums2']), dict(C(k[0] for k in c1['sums2'].elements())))
RES['B'] = {cn: dict(levels=str(d['levn']), mu_rest={str(k): v for k, v in d['mu_rest'].items()}, mirrored_four={str(k): v for k, v in d['mfour'].items()},
                     rel={str(k): v for k, v in d['rel'].items()}, clusters={str(k): v for k, v in d['tab'].items()}, one_root={str(k): str(v) for k, v in d['one'].items()}) for cn, d in BRES.items()}
# B as a criterion
say('\n   C (B as a criterion): \'four on the links + the rest in the second holon; bound iff the sum rests in some stage\'; A <= 4 as R12; nuclides whose rest does not fit one block: no cluster (unbound)')
for cname in list(CLASSES) + ['any marked pair']:
    def pb(k, cname=cname):
        if k[0] + k[1] <= 4: return base(k)
        comp = (k[0] - 2, k[1] - 2)
        if comp not in NAMES: return False
        cl = list(CLASSES) if cname == 'any marked pair' else [cname]
        return any(BRES[c]['tab'][comp]['with_rest'] > 0 for c in cl)
    line('KB %s' % cname, pb)

say('\nchecks: %d, failing: %d %s   (total time %.0f s)' % (len([k for k in RES if isinstance(RES[k], dict) and 'ok' in RES[k]]), len(FAILS), FAILS, time.time() - T0))
json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
