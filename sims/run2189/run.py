"""run2189: frames dealt onto E12's four null links and combined on each link by a PRODUCT.

Frame k on link k mod 4 at height k div 4; every fourth frame touches through a product.
P1 Weyl product (12x12 integer matrices), P2 Clifford product in Cl(E12) (exact Fractions), P3 skipped
(no quaternion/icosian map of E8 roots in src/python/physics/).  See predictions.md (written first).
Exact integers / Fractions only.  Run: .venv/bin/python sims/run2189/run.py > sims/run2189/out.txt
"""
import sys, os, json, itertools, collections, random
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
from fractions import Fraction as Fr
import numpy as np
from physics import e8, tick
from physics.spacetime import cartan, null_links

C = collections.Counter
RES = {}; FAILS = []
def check(key, cond, detail=''):
    print(('OK   ' if cond else 'FAIL ') + key + ((' | ' + str(detail)) if detail != '' else ''), flush=True)
    RES[key] = {'ok': bool(cond), 'detail': str(detail)}
    if not cond: FAILS.append(key)
def say(*a): print(*a, flush=True)

# ============================================================ 0. E12 = E8 + L, basis (a_1..a_8, n_1..n_4)
CA = np.array(e8.CARTAN, dtype=np.int64)
C12 = np.array(cartan(12), dtype=np.int64)
LK = null_links(12)
Bm = np.zeros((12, 12), dtype=np.int64)
for k in range(8): Bm[k, k] = 1
for i in range(4): Bm[:, 8 + i] = LK[i]
JL = -(np.ones((4, 4), dtype=np.int64) - np.eye(4, dtype=np.int64))
G12 = np.zeros((12, 12), dtype=np.int64); G12[:8, :8] = CA; G12[8:, 8:] = JL
say('== 0. setup')
check('0 E12 = E8 + span(n_1..n_4): basis change unimodular and Gram = diag(C_E8, -(J - I))',
      round(abs(np.linalg.det(Bm.astype(float)))) == 1 and (Bm.T @ C12 @ Bm == G12).all())
I12 = np.eye(12, dtype=np.int64); I8 = np.eye(8, dtype=np.int64)
CAinv = np.array([[int(x) for x in row] for row in e8.exact_inverse(e8.CARTAN)], dtype=np.int64)
assert (CAinv @ CA == I8).all()

def vec(a, c=0, i=0):
    v = np.zeros(12, dtype=np.int64); v[:8] = a; v[8 + i] += c; return v
def refl(r):
    assert int(r @ G12 @ r) == 2
    return I12 - np.outer(r, r @ G12)
def rank_int(M):
    A = [[int(x) for x in row] for row in M]; r = 0; rows, cols = len(A), len(A[0])
    for c in range(cols):
        p = next((k for k in range(r, rows) if A[k][c]), None)
        if p is None: continue
        A[r], A[p] = A[p], A[r]
        for k in range(rows):
            if k != r and A[k][c]:
                f, g = A[k][c], A[r][c]
                A[k] = [g * x - f * y for x, y in zip(A[k], A[r])]
        r += 1
    return r
def morder(M, I, cap=200):
    X = M.copy()
    for n in range(1, cap + 1):
        if (X == I).all(): return n
        X = M @ X
    return 0          # 0 = infinite / above cap
def lR(w): return rank_int(w - I8)        # reflection length in W(E8) (Carter): codim of the fixed space
def affine_parts(M, i):
    """M a product of reflections in roots a + c n_i: returns (w, tau) with M x = w x + <tau, x> n_i on E8."""
    assert (M[:, 8 + i] == I12[:, 8 + i]).all(), 'n_i not fixed'
    w = M[:8, :8]; rho = M[8 + i, :8]
    assert all((M[8 + j, :8] == 0).all() for j in range(4) if j != i)
    return w, CAinv @ rho
def ipE8(u, v): return int(np.asarray(u) @ CA @ np.asarray(v))

# ============================================================ A. P2: the Clifford product in Cl(E12)
say('\n== A. P2: geometric (Clifford) product, exact, orthogonal basis over Q')
# E8 simple roots in standard coordinates (Bourbaki), checked against the Cartan matrix
h = Fr(1, 2)
SR = [[h, -h, -h, -h, -h, -h, -h, h], [1, 1, 0, 0, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 0, 0, 0], [0, -1, 1, 0, 0, 0, 0, 0],
      [0, 0, -1, 1, 0, 0, 0, 0], [0, 0, 0, -1, 1, 0, 0, 0], [0, 0, 0, 0, -1, 1, 0, 0], [0, 0, 0, 0, 0, -1, 1, 0]]
SR = [[Fr(x) for x in r] for r in SR]
check('A0 Bourbaki simple roots in standard coordinates have Gram = C_E8',
      all(sum(SR[a][k] * SR[b][k] for k in range(8)) == CA[a, b] for a in range(8) for b in range(8)))
SQ = [1] * 11 + [-3]                      # g0..g7 = e1..e8, g8..g10 = f1..f3, g11 = f0 (f0^2 = -3)
TET = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
NV = [[Fr(0)] * 8 + [Fr(t, 2) for t in TET[i]] + [Fr(1, 2)] for i in range(4)]   # n_i = (f0 + w_i)/2
def ortho_form(u, v): return sum(u[k] * v[k] * SQ[k] for k in range(12))
check('A0 n_i = (f0 + w_i)/2: <n_i, n_j> = 0 if i = j else -1',
      all(ortho_form(NV[i], NV[j]) == (0 if i == j else -1) for i in range(4) for j in range(4)))
def to_ortho(v):
    v = [int(x) for x in v]
    out = [sum(v[a] * SR[a][k] for a in range(8)) for k in range(8)] + [Fr(0)] * 4
    for i in range(4):
        if v[8 + i]: out = [o + v[8 + i] * x for o, x in zip(out, NV[i])]
    return out
# back: solve the 12x12 linear system once (Fractions)
BASIS_O = [to_ortho(I12[:, k]) for k in range(12)]       # columns
def solve_back():
    n = 12; A = [[BASIS_O[c][r] for c in range(n)] + [Fr(1 if r == k else 0) for k in range(n)] for r in range(n)]
    for c in range(n):
        p = next(k for k in range(c, n) if A[k][c] != 0); A[c], A[p] = A[p], A[c]
        piv = A[c][c]; A[c] = [x / piv for x in A[c]]
        for k in range(n):
            if k != c and A[k][c] != 0:
                f = A[k][c]; A[k] = [x - f * y for x, y in zip(A[k], A[c])]
    return [row[n:] for row in A]
BACK = solve_back()
def from_ortho(o): return [sum(BACK[r][k] * o[k] for k in range(12)) for r in range(12)]

def bprod(a, b):
    """product of basis blades (bitmasks) in the orthogonal basis: (sign*metric, mask)."""
    s, x = 0, a >> 1
    while x: s += bin(x & b).count('1'); x >>= 1
    coef = -1 if s & 1 else 1
    com = a & b; k = 0
    while com:
        if com & 1: coef *= SQ[k]
        com >>= 1; k += 1
    return coef, a ^ b
def mv_mul(A, B):
    out = collections.defaultdict(Fr)
    for ma, ca in A.items():
        for mb, cb in B.items():
            s, m = bprod(ma, mb); out[m] += s * ca * cb
    return {m: c for m, c in out.items() if c != 0}
def mv_vec(o): return {1 << k: o[k] for k in range(12) if o[k] != 0}
def mv_add(A, B, s=1):
    out = collections.defaultdict(Fr, A)
    for m, c in B.items(): out[m] += s * c
    return {m: c for m, c in out.items() if c != 0}
def mv_rev(A): return {m: (c if (bin(m).count('1') * (bin(m).count('1') - 1) // 2) % 2 == 0 else -c) for m, c in A.items()}
def mv_prod_vectors(vs):
    V = {0: Fr(1)}
    for v in vs: V = mv_mul(V, mv_vec(to_ortho(v)))
    return V
def sandwich(V, m, x):
    """(-1)^m V x V~ / (V V~): the action of the versor V of m vectors on the vector x (basis coords)."""
    VV = mv_mul(V, mv_rev(V)); assert set(VV) <= {0}, 'V V~ not scalar'
    Y = mv_mul(mv_mul(V, mv_vec(to_ortho(x))), mv_rev(V))
    assert all(bin(k).count('1') == 1 for k in Y), 'not a vector'
    o = [Y.get(1 << k, Fr(0)) / VV[0] * (-1) ** m for k in range(12)]
    return from_ortho(o)

ROOTS = [tuple(int(x) for x in r) for r in e8.ROOTS]; IDX = {r: i for i, r in enumerate(ROOTS)}
RA = np.array(ROOTS, dtype=np.int64)
rng = random.Random(2189)
# A1: same link; c c' term vanishes; cross terms survive
ok1 = ok1b = True
for _ in range(20):
    a, b = rng.sample(ROOTS, 2); i = rng.randrange(4); c, d = rng.randint(-5, 5), rng.randint(-5, 5)
    P = lambda c_, d_: mv_mul(mv_vec(to_ortho(vec(a, c_, i))), mv_vec(to_ortho(vec(b, d_, i))))
    cc = mv_add(mv_add(mv_add(P(c, d), P(c, 0), -1), P(0, d), -1), P(0, 0))
    ok1 &= (cc == {})
    pred = mv_add(mv_mul(mv_vec(to_ortho(vec(a))), mv_vec(to_ortho(vec(b)))),
                  mv_mul(mv_vec(to_ortho(vec(np.array(a) * d - np.array(b) * c))), mv_vec(NV[i])))
    ok1b &= (P(c, d) == pred) and (c * d == 0 or P(c, d) != P(0, 0) or True)
check('A1 same link: (a + c n)(a\' + c\' n) has no c c\' part (n_i^2 = 0)', ok1)
check('A1 same link: (a + c n)(a\' + c\' n) = a a\' + (c\' a - c a\') n exactly (cross terms survive)', ok1b)
# A4: two links: the c c' part is c c' n_i n_j = c c'(-1 + n_i ^ n_j)
ok4 = True
for _ in range(10):
    a, b = rng.sample(ROOTS, 2); i, j = rng.sample(range(4), 2); c, d = rng.randint(1, 5), rng.randint(1, 5)
    P = lambda c_, d_: mv_mul(mv_vec(to_ortho(vec(a, c_, i))), mv_vec(to_ortho(vec(b, d_, j))))
    cc = mv_add(mv_add(mv_add(P(c, d), P(c, 0), -1), P(0, d), -1), P(0, 0))
    ninj = mv_mul(mv_vec(NV[i]), mv_vec(NV[j]))
    ok4 &= cc == {m: c * d * x for m, x in ninj.items()} and ninj.get(0) == -1
check('A4 two links: the c c\' part is c c\' n_i n_j with scalar part -c c\' (nothing collapses across links)', ok4)
# A2, A3: m vectors on one link; V = a_1..a_m + B n_i with (V - a_1..a_m) n_i = 0; action = Weyl product
ok2 = ok3 = True; lens = []
for m in (2, 3, 4, 6, 8):
    for _ in range(3):
        i = rng.randrange(4); seq = [rng.choice(ROOTS) for _ in range(m)]; hs = list(range(m))
        vs = [vec(a, c, i) for a, c in zip(seq, hs)]
        V = mv_prod_vectors(vs[::-1]); A = mv_prod_vectors([vec(a) for a in seq[::-1]])   # v_m ... v_1: v_1 acts first
        ok2 &= mv_mul(mv_add(V, A, -1), mv_vec(NV[i])) == {}
        M = I12.copy()
        for v in vs: M = refl(v) @ M
        ok3 &= all([Fr(int(x)) for x in M[:, k]] == sandwich(V, m, I12[:, k]) for k in range(12))
        lens.append(len(V))
check('A2 on one link V = a_1...a_m + B n_i: (V - a_1...a_m) n_i = 0 (the link part is nilpotent)', ok2)
check('A3 the versor\'s action equals the 12x12 product of the reflections s_(a_k + c_k n_i) (P1 = P2 as actions)', ok3, 'blade counts %s' % lens)
# the nilpotent part is an Eichler map: (1 + u n)(x)(1 - u n) on E8 vectors
say('   reading: V = A (1 + u n_i), (u n_i)^2 = 0, so each link carries an E8 versor A times a null rotation exp(u ^ n_i)')

# ============================================================ B. the tick, E9 states, objects
WT = np.array(tick.tick_matrix(), dtype=np.int64)
TH = np.array(e8.THETA, dtype=np.int64); BITROW = TH @ CA
STD = tick.STANDARD_ORDER
def e9_run(a, ticks):
    """states (W^t a, n_t), t = 0..ticks, by the stack's own action (physics.tick.stack_level_after)."""
    a = np.array(a, dtype=np.int64); n = 0; out = [(tuple(int(x) for x in a), 0)]
    for _ in range(ticks):
        for k in STD:
            if k == 0: n += int(BITROW @ a)
            a = e8.S[k] @ a
        out.append((tuple(int(x) for x in a), n))
    return out
F = {r: tick.day_sum(r) for r in ROOTS}
check('B0 e9_run agrees with physics.tick.stack_level_after (10 roots, 45 ticks)',
      all(e9_run(r, 45)[-1][1] == tick.stack_level_after(r, 45) for r in ROOTS[:10]))

H0 = 1          # the first layer sits one step up its link (a + 1 n_i); H0 = 0 would put layer 0 in E8 itself
def deal(frames, height_of=None, h0=None):
    """frames: list (stack order) of lists of E8 roots (a frame's content). Frame k -> link k mod 4,
    height k div 4 (or height_of(k)). Returns per-link 12x12 products (content in order) and the
    interleaved whole product, plus per-link counts."""
    Ms = [I12.copy() for _ in range(4)]; whole = I12.copy(); cnt = [0] * 4
    for k, content in enumerate(frames):
        i = k % 4; c = (k // 4 + (H0 if h0 is None else h0)) if height_of is None else height_of(k)
        for a in content:
            R = refl(vec(a, c, i)); Ms[i] = R @ Ms[i]; whole = R @ whole; cnt[i] += 1
    return Ms, whole, cnt
def link_summary(Ms):
    out = []
    for i, M in enumerate(Ms):
        w, tau = affine_parts(M, i)
        pm = 1 if (w == I8).all() else (-1 if (w == -I8).all() else 0)
        out.append(dict(order=morder(w, I8), fix=8 - lR(w), lR=lR(w), pm=pm, tau2=ipE8(tau, tau), E12id=bool((M == I12).all())))
    return out

# ============================================================ C. Q1: one root
say('\n== B. Q1: one root.  (i) level reading: a frame = one level of the stack; content = the roots W^t a at the ticks spent there')
def level_frames(r, K, days_margin=4):
    f = F[r]
    if f == 0:
        st = e9_run(r, 30)[:30]
        lv = sorted(set(n for _, n in st))
        return [[a for a, n in st if n == L] for L in lv], len(lv)
    D = days_margin * 2 + (K // abs(f)) + 2
    st = e9_run(r, 30 * D)
    s = -1 if f > 0 else 1                       # a day moves the level by -f
    start = st[30 * days_margin][1]
    frames = []
    for k in range(K):
        L = start + s * k
        frames.append([a for a, n in st if n == L])
    return frames, K
for K in (4, 8, 12):
    agg = collections.defaultdict(C)
    for r in ROOTS:
        fr, nf = level_frames(r, K)
        Ms, whole, cnt = deal(fr)
        sm = link_summary(Ms)
        cls = 'rest' if F[r] == 0 else 'moving'
        agg[cls]['roots'] += 1
        agg[cls]['links lit %d' % sum(1 for x in cnt if x)] += 1
        agg[cls]['reflections per link %s' % (tuple(sorted(cnt)),)] += 1
        agg[cls]['links closed in E8 (w=+-1): %d' % sum(1 for x in sm if x['pm'])] += 1
        agg[cls]['links closed in E12: %d' % sum(1 for x in sm if x['E12id'])] += 1
        agg[cls]['lR multiset %s' % (tuple(sorted(x['lR'] for x in sm)),)] += 1
        agg[cls]['whole product E12 identity %s' % bool((whole == I12).all())] += 1
    say('   K = %d frames:' % K)
    for cls in ('rest', 'moving'):
        say('     %s:' % cls, dict(sorted(agg[cls].items(), key=lambda kv: (-kv[1], kv[0]))[:14]))
    RES['Q1_level_K%d' % K] = {k: dict(v) for k, v in agg.items()}
# one day in the level reading: frames = all levels visited in one day (ticks 0..29)
agg = collections.defaultdict(C)
for r in ROOTS:
    st = e9_run(r, 29)
    lv = sorted(set(n for _, n in st)); s = -1 if F[r] > 0 else 1
    lv = sorted(lv, key=lambda L: s * L)
    fr = [[a for a, n in st if n == L] for L in lv]
    Ms, whole, cnt = deal(fr); sm = link_summary(Ms)
    cls = 'rest' if F[r] == 0 else '|f|=%d' % abs(F[r])
    agg[cls]['roots'] += 1; agg[cls]['levels %d' % len(lv)] += 1
    agg[cls]['links lit %d' % sum(1 for x in cnt if x)] += 1
    agg[cls]['closed E8 %d' % sum(1 for x in sm if x['pm'])] += 1
    agg[cls]['sum lR %d' % sum(x['lR'] for x in sm)] += 1
say('   one day (30 states), levels in the drift direction:')
for cls in sorted(agg): say('     %s:' % cls, dict(sorted(agg[cls].items())))
RES['Q1_day'] = {k: dict(v) for k, v in agg.items()}

# (ii) tick reading: frame k = the state at tick k (one root a frame), link k mod 4, height k div 4
say('   (ii) tick reading: frame k = the root at tick k; over 30, 60, 120 ticks')
for T in (30, 60, 120):
    agg = C()
    for r in ROOTS:
        st = e9_run(r, T - 1)
        Ms, whole, cnt = deal([[a] for a, _ in st]); sm = link_summary(Ms)
        agg['closed E8 %d' % sum(1 for x in sm if x['pm'])] += 1
        agg['closed E8 to +1: %d' % sum(1 for x in sm if x['pm'] == 1)] += 1
        agg['closed E12 %d' % sum(1 for x in sm if x['E12id'])] += 1
        agg['whole E12 id %s' % bool((whole == I12).all())] += 1
    say('     T = %d:' % T, dict(sorted(agg.items())))
    RES['Q1_tick_T%d' % T] = dict(agg)

# (iii) body reading: frame k = generation k mod 4 of a matter root (one day each), height k div 4
say('   (iii) body reading: frame k = the generation C4^(k mod 4) a, height k div 4 (layer) or its own stack level')
MATTER = [r for r in ROOTS if len(set(tick.generations(r))) == 4 and sorted(tick.generation_day_sums(r)) == list(range(min(tick.generation_day_sums(r)), min(tick.generation_day_sums(r)) + 4))]
say('     ladder (matter) roots:', len(MATTER))
for K in (4, 8, 12, 16):
    agg = C()
    for r in MATTER:
        g = tick.generations(r)
        for mode in ('layer', 'level'):
            hf = None if mode == 'layer' else (lambda k, g=g: H0 - (k // 4) * F[g[k % 4]])
            Ms, whole, cnt = deal([[g[k % 4]] for k in range(K)], hf); sm = link_summary(Ms)
            agg[mode + ': closed E8 %d, E12 %d, tau2 %s' % (sum(1 for x in sm if x['pm']), sum(1 for x in sm if x['E12id']),
                                                         tuple(sorted(x['tau2'] for x in sm)))] += 1
    say('     K = %d:' % K, dict(sorted(agg.items(), key=lambda kv: -kv[1])[:8]))
    RES['Q1_body_K%d' % K] = dict(agg)

# ============================================================ D. nucleon objects (run 2175 / 2188, section 0)
R = RA; G = R @ CA @ R.T
W = np.array([IDX[tuple(int(x) for x in WT @ R[i])] for i in range(240)])
BIT = R @ CA @ TH
Fa = np.array([F[r] for r in ROOTS])
def orbit(r):
    o = [int(r)]
    while W[o[-1]] != r: o.append(int(W[o[-1]]))
    return o
cyc5 = [r for r in range(240) if len(orbit(r)) == 5 and Fa[r] == -6 and all(G[r, s] == 1 for s in orbit(r)[1:])]
H5 = orbit(min(cyc5)); assert set(cyc5) == set(H5)
f3 = [r for r in range(240) if sorted(int(x) for x in G[r, H5]) == [0, 0, 1, 1, 1]]
def EO(r):
    s, e, o = r, 0, 0
    for t in range(30):
        s = W[s]; b = int(BIT[s])
        if t % 2 == 0: e += b
        else: o += b
    return (e, o)
Pn = [r for r in f3 if EO(r) == (-9, 6)]; Nn = [r for r in f3 if EO(r) == (6, -9)]
assert len(Pn) == 10 and len(Nn) == 10
NUC = Pn + Nn; KIND = {r: 'p' for r in Pn}; KIND.update({r: 'n' for r in Nn})
FOURS = [f for f in itertools.combinations(NUC, 4) if all(G[i, j] == 0 for i, j in itertools.combinations(f, 2))]
assert len(FOURS) == 30
say('\n== C. Q2: nucleon clusters (objects of runs 2175, 2188: 10 proton roots, 10 neutron roots, 30 closed fours)')
check('C0 every closed four has two of each kind', all(sorted(KIND[x] for x in f) == ['n', 'n', 'p', 'p'] for f in FOURS))

def closure_scan(frames_fn, Amax, label):
    """frames_fn(A) -> frames (list of lists of root indices) holding A nucleons; returns rows by A."""
    rows = []
    for A in range(1, Amax + 1):
        fr = frames_fn(A)
        if fr is None: continue
        Ms, whole, cnt = deal([[ROOTS[x] for x in c] for c in fr]); sm = link_summary(Ms)
        rows.append(dict(A=A, cnt=cnt, pm=[x['pm'] for x in sm], lR=[x['lR'] for x in sm], tau2=[x['tau2'] for x in sm],
                         E12=[x['E12id'] for x in sm], whole_id=bool((whole == I12).all()),
                         whole_w_pm=int(1 if (whole[:8, :8] == I8).all() else -1 if (whole[:8, :8] == -I8).all() else 0),
                         B=sum(m - l for m, l in zip(cnt, [x['lR'] for x in sm]))))
    allE8 = [r['A'] for r in rows if all(r['pm'])]; allE12 = [r['A'] for r in rows if all(r['E12'])]
    say('   %s: all four links closed in E8 at A =' % label, allE8[:20])
    say('   %s: all four closed in E12 at A =' % label, allE12[:20], '| whole interleaved product E12 identity at A =',
        [r['A'] for r in rows if r['whole_id']][:20], '| its E8 block +-1 at A =', [r['A'] for r in rows if r['whole_w_pm']][:20])
    say('   %s: binding B = sum (m_i - l_R(w_i)) by A:' % label, ' '.join('%d:%d' % (r['A'], r['B']) for r in rows[:48]))
    return rows

# S1: the free chain, a linked pair alternating, one nucleon a frame
links = [(p, n) for p in Pn for n in Nn if G[p, n] == -1]
p0, n0 = links[0]
rows = closure_scan(lambda A: [[p0 if k % 2 == 0 else n0] for k in range(A)], 64, 'S1 free chain p,n,p,n,..')
RES['S1'] = rows
check('C1 free chain: all links closed in E8 exactly at A = 8, 16, 24, ... (prediction C1)',
      [r['A'] for r in rows if all(r['pm'])] == list(range(8, 65, 8)))
check('C1 free chain: never closed in E12 (prediction C1)', not any(all(r['E12']) for r in rows))
say('   S1 tau^2 per link at A = 8, 16, 24, 32:', [r['tau2'] for r in rows if r['A'] in (8, 16, 24, 32)])

# S2: alphas, one closed four a frame
say('\n   S2: alphas, one closed four a frame.  The four-spaces of the 30 fours:')
def wof(seq):
    w = I8.copy()
    for x in seq: w = e8.reflection(ROOTS[x]) @ w
    return w
AW = [wof(f) for f in FOURS]
check('C2 an alpha\'s E8 part is -1 on the span of its four, +1 across (l_R = 4, order 2)',
      all(lR(w) == 4 and (w @ w == I8).all() and all((w @ R[x] == -R[x]).all() for x in f) for w, f in zip(AW, FOURS)))
same = sum(1 for a in range(30) for b in range(a + 1, 30) if (AW[a] == AW[b]).all())
comp = sum(1 for a in range(30) for b in range(a + 1, 30) if (AW[a] @ AW[b] == -I8).all())
spans = len(set(w.tobytes() for w in AW))
say('     distinct four-spaces among the 30 fours: %d; pairs with the same space: %d; complementary pairs (product -1): %d' % (spans, same, comp))
RES['S2_spans'] = dict(distinct=spans, same=same, complementary=comp)
# least number of alphas on one link whose E8 product is +-1 (products of 1..4 alpha involutions, with repeats allowed)
prods = {1: {w.tobytes() for w in AW}}
pairs = {}
for a in range(30):
    for b in range(30):
        pairs.setdefault((AW[a] @ AW[b]).tobytes(), (a, b))
prods[2] = set(pairs)
idb, mib = I8.tobytes(), (-I8).tobytes()
trip_pm = [(a, b, c) for a in range(30) for b in range(30) for c in range(30)
           if ((AW[a] @ AW[b] @ AW[c]) == I8).all() or ((AW[a] @ AW[b] @ AW[c]) == -I8).all()]
say('     a link closes (E8 part +-1) with 1 alpha: %s; 2 alphas: +1 %s (a = b only: %s), -1 %s; 3 alphas: %d triples' % (
    idb in prods[1] or mib in prods[1], idb in prods[2],
    all(a == b for a in range(30) for b in range(30) if (AW[a] @ AW[b] == I8).all()), mib in prods[2], len(trip_pm)))
RES['S2_closable'] = dict(one=bool(idb in prods[1] or mib in prods[1]), two_id=bool(idb in prods[2]), two_minus=bool(mib in prods[2]), three=len(trip_pm))
# the alpha chain: a fixed cyclic choice; (a) the same four every frame, (b) fours in tick order (the tick acts on fours)
WF = {f: tuple(sorted(int(W[x]) for x in f)) for f in FOURS}
FI = {tuple(sorted(f)): k for k, f in enumerate(FOURS)}
check('C2 the tick maps closed fours to closed fours', all(WF[f] in FI for f in FOURS))
WF = {f: FOURS[FI[WF[f]]] for f in FOURS}
f0 = FOURS[0]
seqs = {'same four every frame': lambda n: [f0] * n}
def tick_seq(n):
    out, f = [], f0
    for _ in range(n): out.append(f); f = WF[f]
    return out
seqs['fours in tick order (W f)'] = tick_seq
comp_of = {a: [b for b in range(30) if (AW[a] @ AW[b] == -I8).all()] for a in range(30)}
if comp_of[0]:
    seqs['a four and its complement alternating'] = lambda n: [f0 if k % 2 == 0 else FOURS[comp_of[0][0]] for k in range(n)]
for name, fn in seqs.items():
    rows2 = closure_scan(lambda A, fn=fn: None if A % 4 else [list(f) for f in fn(A // 4)], 4 * 40, 'S2 ' + name)
    RES['S2 ' + name] = [dict(A=r['A'], pm=r['pm'], E12=r['E12'], B=r['B'], tau2=r['tau2']) for r in rows2]
say('     the orbit of f0 under the tick has', len(set(tick_seq(40))), 'fours')

say('\n   the same with H0 = 0 (the first layer has no link part):')
H0 = 0
closure_scan(lambda A: [[p0 if k % 2 == 0 else n0] for k in range(A)], 32, 'S1 (H0 = 0)')
closure_scan(lambda A: None if A % 4 else [list(f0)] * (A // 4), 64, 'S2 same four (H0 = 0)')
H0 = 1

# S3: nucleons in tick order, one a frame: frame k = W^k r
say('\n   S3: one nucleon root followed by the tick, frame k = W^k r (the ring of ten, alternating kinds)')
summ = C()
for r in NUC:
    o = orbit(r)
    rows3 = [None]
    def fn(A, o=o): return [[o[k % len(o)]] for k in range(A)]
    Ms_rows = []
    for A in range(1, 81):
        Ms, whole, cnt = deal([[ROOTS[x] for x in c] for c in fn(A)]); sm = link_summary(Ms)
        if all(x['pm'] for x in sm): Ms_rows.append(A)
    summ[tuple(Ms_rows[:8])] += 1
    kinds_on_links = [sorted(set(KIND[o[k % len(o)]] for k in range(i, 40, 4))) for i in range(4)]
say('     A <= 80 at which all four links close in E8, by starting root:', dict(summ))
say('     kinds on the four links (last root):', kinds_on_links, '| orbit length', len(orbit(NUC[0])))
RES['S3'] = {str(k): v for k, v in summ.items()}
rowsS3 = closure_scan(lambda A: [[orbit(NUC[0])[k % 10]] for k in range(A)], 80, 'S3 tick order from p_0')

# S4: free choice on one link: least m with a word of m nucleon reflections at heights 0..m-1 equal to the
# identity of E12 (full closure, tau = 0), by meet in the middle.  Affine pairs (w, tau) composed exactly.
say('\n   S4: free choice: least number m of nucleon frames on ONE link (heights 0..m-1) whose product is the identity of E12')
NREF = {x: refl(vec(ROOTS[x], 0, 0)) for x in NUC}
RCACHE = {}
def rc(x, c):
    if (x, c) not in RCACHE: RCACHE[(x, c)] = refl(vec(ROOTS[x], c, 0))
    return RCACHE[(x, c)]
def link_mats(word, h0):
    M = I12.copy()
    for k, x in enumerate(word): M = rc(x, h0 + k) @ M     # heights h0, h0+1, ...
    return M
OPP = {tuple(-v for v in ROOTS[x]): None for x in NUC}
NUCPM = NUC + [IDX[r] for r in OPP]
found = {}
for m, pool, lab in ((4, NUCPM, 'sanity: nucleon roots AND their opposites'), (2, NUC, ''), (4, NUC, ''), (6, NUC, ''), (8, NUC, '')):
    half = m // 2
    right = {}
    for wd in itertools.product(pool, repeat=half):
        M = link_mats(wd, H0); right.setdefault(M.astype(np.int16).tobytes(), wd)
    hits = 0; ex = None
    for wd in itertools.product(pool, repeat=half):
        M = link_mats(wd, H0 + half)                    # applied after the right half
        inv = np.round(np.linalg.inv(M.astype(float))).astype(np.int64)
        key = inv.astype(np.int16).tobytes()
        if key in right:
            hits += 1
            if ex is None: ex = (right[key], wd)
    found[(m, lab or 'nucleons')] = hits
    say('     m = %d %s: words (right half representative) closing in E12: %d' % (m, lab, hits), '| example', ex and [[KIND.get(x, '-' + ('p' if tuple(-v for v in ROOTS[x]) in [ROOTS[y] for y in Pn] else 'n')) for x in part] for part in ex])
    del right
RES['S4_full_closure_counts'] = {str(k): v for k, v in found.items()}

# ============================================================ E. across links
say('\n== D. across links')
Ms, whole, cnt = deal([[ROOTS[p0 if k % 2 == 0 else n0]] for k in range(8)])
grouped = Ms[3] @ Ms[2] @ Ms[1] @ Ms[0]
say('   S1 at A = 8: each link w = 1;  grouped product == interleaved product: %s;  interleaved E12 identity: %s' % (
    bool((grouped == whole).all()), bool((whole == I12).all())))
say('   interleaved product: E8 block identity %s; order %s (0 = infinite or > 200)' % (bool((whole[:8, :8] == I8).all()), morder(whole, I12)))
comm = [[bool((Ms[i] @ Ms[j] == Ms[j] @ Ms[i]).all()) for j in range(4)] for i in range(4)]
say('   do the four link products commute (S1, A = 8)?', comm)
RES['E'] = dict(grouped_eq_interleaved=bool((grouped == whole).all()), whole_id=bool((whole == I12).all()), commute=comm)
# the day T^30 = E(n_1, -b) as a link element, for comparison
bvec = np.array(tick.day_vector(), dtype=np.int64)
say('   for comparison, the day vector b has |b|^2 =', ipE8(bvec, bvec))

say('\nFAILS:', FAILS)
json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
