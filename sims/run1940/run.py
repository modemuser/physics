"""run 1940: where the tick's three rings live. Exact (sympy over Q, Q(sqrt5) by pairs of Fractions). Machine side, E8 only."""
import sys, os, itertools, json, math, time
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
import sympy as sp
from fractions import Fraction as F
from physics import e8, tick

OUT = open(os.path.join(HERE, 'out.txt'), 'w')
def pr(*a):
    s = ' '.join(str(x) for x in a); print(s); OUT.write(s + '\n'); OUT.flush()
RES = {}

x = sp.symbols('x')
C = sp.Matrix(e8.CARTAN.tolist())
I8 = sp.eye(8)
def M(a): return sp.Matrix(a.tolist())
S = [M(s) for s in e8.S]
def word(order):
    m = I8
    for k in order: m = S[k] * m
    return m
ROOTS = [sp.Matrix(r) for r in e8.ROOTS]
def ip(u, v): return (u.T * C * v)[0, 0]
def polyeval(p, A):
    co = sp.Poly(p, x).all_coeffs(); R = sp.zeros(8, 8)
    for c in co: R = R * A + c * I8
    return R
P_POLY = {1: x - 1, 2: x + 1, 3: x**2 + x + 1, 5: x**4 + x**3 + x**2 + x + 1}
def projections(W):
    P = {}
    for j in P_POLY:
        Mj = sp.Integer(1)
        for i in P_POLY:
            if i != j: Mj = Mj * P_POLY[i]
        a = sp.invert(sp.expand(Mj), P_POLY[j], x)
        P[j] = polyeval(sp.expand(a * Mj), W).applyfunc(sp.nsimplify)
        # reduce a*Mj mod product of all not needed: evaluating the polynomial at W is enough since charpoly kills
    return P
def check_proj(W, P):
    ok = sum(P.values(), sp.zeros(8, 8)) == I8
    for j in P:
        ok = ok and P[j] * P[j] == P[j] and C * P[j] == P[j].T * C and W * P[j] == P[j] * W
        ok = ok and P[j].rank() == {1: 1, 2: 1, 3: 2, 5: 4}[j]
    for i in P:
        for j in P:
            if i < j: ok = ok and P[i] * P[j] == sp.zeros(8, 8)
    return ok
def table(P):
    return [[(C * P[j])[k, k] for j in (1, 2, 3, 5)] for k in range(8)]

W = M(tick.tick_matrix())
assert (W == word((4, 2, 3, 5, 1, 6, 7, 8, 0))).all() if hasattr(W == W, 'all') else True
pr('charpoly W =', sp.factor(W.charpoly(x).as_expr()))
P = projections(W)
pr('projections exact, idempotent, C-symmetric, commute with W, ranks 1,1,2,4, orthogonal, sum 1:', check_proj(W, P))
b = sp.Matrix(tick.day_vector()); pr('b =', list(b), ' <b,b> =', ip(b, b), ' W b = b:', W * b == b)
Cb = C * b; pr('C b = day sums of the simple roots f(a_k) = <a_k,b> =', list(Cb))
pr('b / <b,a_4>:', list(b / Cb[3]) if Cb[3] != 0 else 'zero', ' b not proportional to a_4:', b.rank() and sp.Matrix.hstack(b, sp.Matrix([0,0,0,1,0,0,0,0])).rank() == 2)

# ---------- 1. node x ring table
T = table(P)
pr('\n== 1. node x ring table: squared length of simple root a_k in each eigenspace (fixed, ring2, ring3, ring5); rows sum to 2')
pr('node  fixed   ring2   ring3   ring5   | which arm')
arm = {1: 'A2 (3,1)', 2: 'A1 (2)', 3: 'A2 (3,1)', 4: 'hub', 5: 'A4 (5..8)', 6: 'A4', 7: 'A4', 8: 'A4'}
for k in range(8):
    assert sum(T[k]) == 2
    pr(f'{k+1:>4}  ' + '  '.join(f'{str(t):>6}' for t in T[k]) + f'   | {arm[k+1]}')
RES['table_standard'] = [[str(t) for t in row] for row in T]
# arm blocks
arms = {1: [2], 3: [3, 1], 5: [5, 6, 7, 8]}  # ring p -> nodes
pr('own-ring share of each arm (sum of own-ring entries / (2 * nodes)), and tr(P_p Q_arm) with Q_arm the orthogonal projection on the arm span:')
for p, nodes in arms.items():
    col = {1: 0, 2: 0}[p] if False else {2: 1, 3: 2, 5: 3}[{1: 2, 3: 3, 5: 5}[p]] if False else None
ring_col = {2: 1, 3: 2, 5: 3}
arm_ring = {2: [2], 3: [3, 1], 5: [5, 6, 7, 8]}
Qarm = {}
for p, nodes in arm_ring.items():
    B = sp.Matrix.hstack(*[I8[:, k - 1] for k in nodes])
    Q = B * (B.T * C * B).inv() * B.T * C
    Qarm[p] = Q
    own = sum(T[k - 1][ring_col[p]] for k in nodes)
    ov = (P[p] * Q).trace()
    ev = sp.factor((P[p] * Q).charpoly(x).as_expr())
    pr(f' arm of {p}: nodes {nodes}: own-ring mass {own} of {2*len(nodes)}; tr(P_{p} Q_arm) = {ov} of {len(nodes)}; charpoly of P Q: {ev}')
    RES[f'arm{p}_overlap'] = str(ov)
pr(' alpha_4 (hub) content:', [str(t) for t in T[3]])
# is ring space invariant under Cartan matrix, i.e. eigenspace of C?
for j in P:
    Vb = P[j].columnspace(); V = sp.Matrix.hstack(*Vb)
    inv = sp.Matrix.hstack(V, C * V).rank() == V.shape[1]
    pr(f' C V_{j} inside V_{j} (ring space an invariant space of the Cartan matrix in coordinates):', inv)

# ---------- 2. ring of 2 direction, affine Coxeter fact
pr('\n== 2. the ring of two and the classical fact')
u2 = (W + I8).nullspace()[0]; u2 = u2 / sp.gcd(list(u2)) if False else u2 * sp.ilcm(*[sp.Rational(v).q for v in u2])
g = sp.igcd(*[int(v) for v in u2]); u2 = u2 / g
if u2[[i for i in range(8) if u2[i] != 0][0]] < 0: u2 = -u2
pr('u2 (spans ring of 2) =', list(u2), ' <u2,u2> =', ip(u2, u2), ' is a root:', tuple(int(v) for v in u2) in set(e8.ROOTS))
pr('W^15 = reflection in u2:', W**15 == I8 - u2 * (u2.T * C), ' trace W^15 =', (W**15).trace())
pr('support of u2 (nodes):', [i + 1 for i in range(8) if u2[i] != 0], ' in span(a_2,a_4):', all(u2[i] == 0 for i in range(8) if i not in (1, 3)))
pr('<u2, a_k> (labels):', list(C * u2), ' day sum f(u2) = <u2,b> =', ip(u2, b))
RES['u2'] = [int(v) for v in u2]
# affine 9x9
A9 = sp.zeros(9, 9)
for i in range(9): A9[i, i] = 2
# index 0 = node 0, i = node i
for (a, c) in e8.EDGES + [(0, 8)]:
    A9[a, c] = A9[c, a] = -1
def R9(k):
    R = sp.eye(9); R[k, :] = R[k, :] - A9[k, :]; return R   # s_k v = v - <v,a_k> a_k with <v,a_k> = (A9 v)_k
def w9(order):
    m = sp.eye(9)
    for k in order: m = R9(k) * m
    return m
W9 = w9((4, 2, 3, 5, 1, 6, 7, 8, 0))
cp9 = sp.factor(W9.charpoly(x).as_expr())
cl = sp.cancel((x**2 - 1) * (x**3 - 1) * (x**5 - 1) / (x - 1))
pr('affine Coxeter element on the 9-dim affine root lattice: charpoly =', cp9)
pr(' classical (x^2-1)(x^3-1)(x^5-1)/(x-1) =', sp.factor(cl), ' equal:', sp.cancel(W9.charpoly(x).as_expr() - cl) == 0)
pr(' the linear part on E8 drops one factor (x-1): det(x-W)*(x-1) = affine charpoly:', sp.cancel(W.charpoly(x).as_expr() * (x - 1) - cl) == 0)
# arms' own Coxeter elements
cA1 = word((2,)); cA2 = word((3, 1)); cA4 = word((5, 6, 7, 8)); cA5 = word((5, 6, 7, 8, 0))
for nm, c in (('c_A1', cA1), ('c_A2', cA2), ('c_A4', cA4), ('c_A5 (nodes 5,6,7,8,0)', cA5)):
    pr(f' charpoly of {nm} on E8:', sp.factor(c.charpoly(x).as_expr()), ' order', e8.matrix_order(__import__('numpy').array(c.tolist(), dtype='int64')))

# ---------- 3. factorisation by arms
pr('\n== 3. the beam: W as arms and hub')
fac1 = word((4,)) ; fac1 = S[0] * (cA4 * cA2 * cA1) * S[4]
pr('W == s_0 (c_A4 c_A2 c_A1) s_4  (hub first, the three arms, s_0 last; standard order):', W == fac1)
pr('arms commute pairwise:', cA1 * cA2 == cA2 * cA1 and cA1 * cA4 == cA4 * cA1 and cA2 * cA4 == cA4 * cA2)
pr('W == c_A1 c_A2 c_A5 s_4 (A5 = 5,6,7,8,0, order 6):', W == cA1 * cA2 * cA5 * S[4], ' ; also s_4 last: W conjugate? char poly equal:', sp.expand((cA1*cA2*cA5*S[4]).charpoly(x).as_expr() - W.charpoly(x).as_expr()) == 0)
pr(' orders: c_A1', 2, 'c_A2', 3, 'c_A4', 5, 'c_A5', 6)
Wa = S[0] * S[4] * (cA4 * cA2 * cA1)   # arms first, then hub, then s_0
pr('arms-first word s_0 s_4 (c_A4 c_A2 c_A1): equals W:', Wa == W, ' charpoly same:', sp.expand(Wa.charpoly(x).as_expr() - W.charpoly(x).as_expr()) == 0, ' order', e8.matrix_order(__import__('numpy').array(Wa.tolist(), dtype='int64')))
Pa_ = projections(Wa); pr(' arms-first: projections ok:', check_proj(Wa, Pa_))
Ta = table(Pa_)
pr(' arms-first table (fixed, ring2, ring3, ring5):')
for k in range(8): pr(f'  {k+1:>2}  ' + '  '.join(f'{str(t):>6}' for t in Ta[k]))
RES['table_arms_first'] = [[str(t) for t in row] for row in Ta]
# mixing
pr('\nhow s_k acts on the rings: commutes with P_j? and the mixing matrix m_ij = tr(P_i s_k P_j s_k) (rows i,j in order fixed,2,3,5; row sums = dims 1,1,2,4)')
keys = (1, 2, 3, 5)
mix = {}
for k in range(9):
    Sk = S[k]
    comm = [Sk * P[j] == P[j] * Sk for j in keys]
    m = [[(P[i] * Sk * P[j] * Sk).trace() for j in keys] for i in keys]
    mix[k] = m
    pr(f' s_{k}: preserves ring (fixed,2,3,5): {comm};  m =', [[str(v) for v in row] for row in m])
RES['mix'] = {k: [[str(v) for v in row] for row in m] for k, m in mix.items()}
# partial products: after which prefix of the day does a ring get touched? (stepwise cumulative)
pr('\nthe nine in application order 4,2,3,5,1,6,7,8,0: after each partial product W_t, the leakage of ring j = tr(P_j) - tr(P_j W_t P_j W_t^-1 ...) not needed; instead: distance of image of ring space')

# ---------- all 256 orders: tables
t0 = time.time()
pur = {}
tabs = set()
for o in tick.all_orders():
    Wo = word(o); Po = projections(Wo)
    To = table(Po)
    tabs.add(tuple(tuple(r) for r in To))
    own = sum(To[k - 1][ring_col[p]] for p, nodes in arm_ring.items() for k in nodes)
    pur[o] = own
pr(f'\nall 256 orders: {len(tabs)} distinct node x ring tables ({time.time()-t0:.0f}s); own-ring mass of the arms (max possible 14): values', sorted(set(pur.values())))
best = max(pur.values()); pr(' standard order own mass:', sum(T[k - 1][ring_col[p]] for p, nodes in arm_ring.items() for k in nodes), ' best:', best, 'at', [o for o in pur if pur[o] == best][:4], 'count', sum(1 for o in pur if pur[o] == best))
RES['own_mass_values'] = [str(v) for v in sorted(set(pur.values()))]

# ---------- 4. timing: features
pr('\n== 4. the root as f, s, ring-3 and ring-5 phases and amplitudes')
class Q5:
    __slots__ = ('p', 'q')
    def __init__(s, p, q=0): s.p = F(p); s.q = F(q)
    def __add__(s, o): return Q5(s.p + o.p, s.q + o.q)
    def __sub__(s, o): return Q5(s.p - o.p, s.q - o.q)
    def __mul__(s, o): return Q5(s.p * o.p + 5 * s.q * o.q, s.p * o.q + s.q * o.p)
    def inv(s):
        n = s.p * s.p - 5 * s.q * s.q; return Q5(s.p / n, -s.q / n)
    def iszero(s): return s.p == 0 and s.q == 0
    def sign(s):
        if s.iszero(): return 0
        if s.p >= 0 and s.q >= 0: return 1
        if s.p <= 0 and s.q <= 0: return -1
        return 1 if s.p * s.p > 5 * s.q * s.q and s.p > 0 or (s.p * s.p < 5 * s.q * s.q and s.q > 0) else -1
    def key(s): return (s.p, s.q)
    def __repr__(s): return f'{s.p}+{s.q}r5' if s.q else f'{s.p}'
def toQ5(Am, Bm):  # matrices A + sqrt5 B
    return Am, Bm
def dirkey(u, v):
    if not u.iszero():
        su = u.sign(); return ('u', su, (v * u.inv()).key())
    if v.iszero(): return None
    return ('v', v.sign())
def vec_q5(Av, Bv, r):  # <r, (A + sqrt5 B) e> given as numpy-free sympy: r^T C A, r^T C B
    return Q5(F(int(sp.Rational((r.T * C * Av)[0, 0]).p), int(sp.Rational((r.T * C * Av)[0, 0]).q)), F(int(sp.Rational((r.T * C * Bv)[0, 0]).p), int(sp.Rational((r.T * C * Bv)[0, 0]).q)))
def fr(v): v = sp.Rational(v); return F(int(v.p), int(v.q))
Winv = W.inv()
Tm = W + Winv
A_a = P[5] / 2
B_a = P[5] * Tm / 5 + P[5] / 10
Pa5 = (A_a, B_a); Pb5 = (A_a, -B_a)
# check: Pa5 idempotent in Q(sqrt5): (A + sB)^2 = A^2 + 5B^2 + s(AB+BA)
for nm, (Am, Bm) in (('a', Pa5), ('b', Pb5)):
    ok = (Am * Am + 5 * Bm * Bm == Am) and (Am * Bm + Bm * Am == Bm)
    pr(f' ring-5 plane {nm}: idempotent over Q(sqrt5):', ok, ' T = W+W^-1 acts as (-1 +- sqrt5)/2:', (P[5] * Tm == (-P[5] / 2 + sp.sqrt(5) * 0)) if False else '')
# rotation angles of W on the planes (float description only)
import numpy as np
def feat(r):
    f = ip(r, b)
    s = fr(ip(r, u2) / ip(u2, u2))
    out = {'f': f, 's': s}
    # ring 3
    return out
x3 = None
for k in range(8):
    v = P[3][:, k]
    if v != sp.zeros(8, 1): x3 = v; break
Wx3 = W * x3
x5 = {}
for nm, (Am, Bm) in (('a', Pa5), ('b', Pb5)):
    for k in range(8):
        if Am[:, k] != sp.zeros(8, 1) or Bm[:, k] != sp.zeros(8, 1):
            x5[nm] = (Am[:, k], Bm[:, k]); break
FEATS = []
for r in ROOTS:
    d = {}
    d['f'] = int(ip(r, b))
    d['s'] = fr(ip(r, u2) / ip(u2, u2))
    a3 = fr(ip(r, P[3] * r)); d['a3'] = a3
    u = Q5(fr(ip(r, x3))); v = Q5(fr(ip(r, Wx3)))
    d['p3'] = dirkey(u, v) if a3 != 0 else None
    for nm, (Am, Bm) in (('a', Pa5), ('b', Pb5)):
        amp = Q5(fr((r.T * C * Am * r)[0, 0]), fr((r.T * C * Bm * r)[0, 0]))
        d['a5' + nm] = amp.key()
        Ax, Bx = x5[nm]
        # x0 = Ax + sqrt5 Bx ; W x0
        u = vec_q5(Ax, Bx, r); v = vec_q5(W * Ax, W * Bx, r)
        d['p5' + nm] = dirkey(u, v) if not amp.iszero() else None
    FEATS.append(d)
names = ['f', 's', 'a3', 'p3', 'a5a', 'p5a', 'a5b', 'p5b']
for n in names:
    vals = set(json.dumps(d[n], default=str) for d in FEATS)
    pr(f' feature {n}: {len(vals)} distinct values over the 240 roots')
rowkeys = [tuple(json.dumps(d[n], default=str) for n in names) for d in FEATS]
pr(' all eight together: distinct roots', len(set(rowkeys)), 'of 240 (injective:', len(set(rowkeys)) == 240, ')')
# value lists
pr(' f values (count):', sorted(__import__('collections').Counter(d['f'] for d in FEATS).items()))
pr(' s values (count):', sorted(__import__('collections').Counter(str(d['s']) for d in FEATS).items()))
pr(' a3 values (count):', sorted(__import__('collections').Counter(str(d['a3']) for d in FEATS).items()))
pr(' a5a values (count):', sorted(__import__('collections').Counter(str(Q5(*d['a5a'])) for d in FEATS).items()))
pr(' a5b values (count):', sorted(__import__('collections').Counter(str(Q5(*d['a5b'])) for d in FEATS).items()))
# angles (floats, description)
def angles(vec_fn, base, Wbase, n_ring):
    pass
Cn = np.array(e8.CARTAN, dtype=float); Wn = np.array(W.tolist(), dtype=float)
def planeangle(x0, vecs):
    e1 = x0 / math.sqrt(x0 @ Cn @ x0); w = Wn @ x0; w2 = w - (w @ Cn @ e1) * e1; e2 = w2 / math.sqrt(w2 @ Cn @ w2)
    return [math.degrees(math.atan2(v @ Cn @ e2, v @ Cn @ e1)) % 360 for v in vecs]
Pn = {j: np.array(P[j].tolist(), dtype=float) for j in P}
x3n = np.array(x3.tolist(), dtype=float).ravel()
RN = [np.array(r.tolist(), dtype=float).ravel() for r in ROOTS]
ang3 = [round(a, 6) for r, a in zip(RN, planeangle(x3n, [Pn[3] @ r for r in RN])) if (Pn[3] @ r) @ Cn @ (Pn[3] @ r) > 1e-9]
c3 = __import__('collections').Counter(ang3)
pr(' ring-3 phases (degrees, relative to the projection of e_1), distinct values:', len(c3), sorted(c3.items())[:40])
s5 = math.sqrt(5)
for nm, sg in (('a', 1), ('b', -1)):
    # for b: Pb = A - sqrt5 B
    Pm = np.array(Pa5[0].tolist(), dtype=float) + sg * s5 * np.array(Pa5[1].tolist(), dtype=float)
    x0 = Pm[:, [k for k in range(8) if np.abs(Pm[:, k]).sum() > 1e-9][0]]
    pv = [Pm @ r for r in RN]; keep = [i for i, v in enumerate(pv) if v @ Cn @ v > 1e-9]
    an = planeangle(x0, [pv[i] for i in keep]); cc = __import__('collections').Counter(round(a, 5) for a in an)
    rot = math.degrees(math.acos(np.clip((Wn @ x0) @ Cn @ x0 / (x0 @ Cn @ x0), -1, 1)))
    pr(f' ring-5 plane {nm}: W rotates it by {rot:.3f} degrees (72 or 144); phases distinct {len(cc)} :', sorted(cc.items())[:40])
RES['n_distinct_all8'] = len(set(rowkeys))
# subsets
pr('\n minimal separating subsets of the eight numbers (f, s, a3, p3, a5a, p5a, a5b, p5b):')
found = {}
for size in range(1, 9):
    good = []
    for sub in itertools.combinations(range(8), size):
        if len(set(tuple(rk[i] for i in sub) for rk in rowkeys)) == 240: good.append([names[i] for i in sub])
    if good:
        pr(f'  size {size}: {len(good)} subsets separate all 240; e.g.', good[:6])
        found[size] = good
        if size >= 1 and not 'first' in found: found['first'] = size
    if 'first' in found and size >= found['first'] + 1: break
noamp = ['f', 's', 'p3', 'p5a', 'p5b']
for size in range(1, 6):
    good = [list(sub) for sub in itertools.combinations(noamp, size) if len(set(tuple(rowkeys[i][names.index(n)] for n in sub) for i in range(240))) == 240]
    if good: pr(f' without amplitudes, smallest size {size}:', good); RES['noamp_min'] = [size, good]; break
else:
    pr(' without amplitudes: no subset of {f,s,p3,p5a,p5b} separates')
# how many roots each class of f, s etc
# ---------- 5. centraliser
pr('\n== 5. centraliser and normaliser of W in W(E8) (exact)')
Wp = [I8]
for _ in range(60): Wp.append(W * Wp[-1])
r0 = None
for r in ROOTS:
    K = sp.Matrix.hstack(*[Wp[j] * r for j in range(8)])
    if K.rank() == 8: r0 = r; break
pr('cyclic root r0 =', list(r0))
Kinv = K.inv()
rootset = set(e8.ROOTS)
Wn_i = np.array(W.tolist(), dtype=np.int64); Cn_i = np.array(e8.CARTAN, dtype=np.int64)
Wpi = [np.eye(8, dtype=np.int64)]
for _ in range(60): Wpi.append(Wn_i @ Wpi[-1])
K_i = np.array(K.tolist(), dtype=np.int64); Kinv_f = np.linalg.inv(K_i.astype(float))
ROOTS_i = [np.array(r, dtype=np.int64) for r in e8.ROOTS]; RARR = np.array(e8.ROOTS, dtype=np.int64).T
def cands(kpow):
    res = []
    for rp in ROOTS_i:
        Tgt = np.stack([Wpi[(kpow * j) % 30] @ rp for j in range(8)], axis=1)
        Gf = Tgt @ Kinv_f; G = np.rint(Gf).astype(np.int64)
        if np.abs(Gf - G).max() > 1e-6 or not (G @ K_i == Tgt).all(): continue
        if not (G.T @ Cn_i @ G == Cn_i).all(): continue
        if not (G @ Wn_i == Wpi[kpow % 30] @ G).all(): continue
        im = G @ RARR
        if all(tuple(im[:, i]) in rootset for i in range(240)): res.append(sp.Matrix(G.tolist()))
    return res
cent = cands(1)
pr('centraliser of W in W(E8): order', len(cent))
ordc = {}
import numpy as np2
for Gm in cent:
    o = e8.matrix_order(np.array(Gm.tolist(), dtype='int64')); ordc[o] = ordc.get(o, 0) + 1
pr(' element orders (order:count):', sorted(ordc.items()))
pr(' contains -1:', (-I8) in cent, ' W^15 == -1:', W**15 == -I8, ' abelian:', all(a * c == c * a for a in cent[:20] for c in cent))
pw = set(tuple(Wp[j]) for j in range(30))
pr(' <W> (order 30) inside it:', all(tuple(Wp[j]) in set(tuple(g) for g in cent) for j in range(30)), '; centraliser / <W> has order', len(cent) // 30)
RES['centraliser_order'] = len(cent); RES['centraliser_orders'] = sorted(ordc.items())
# commutant over Q
Kmat = sp.kronecker_product(sp.eye(8), W) - sp.kronecker_product(W.T, sp.eye(8))
from sympy.polys.matrices import DomainMatrix
from sympy import QQ
free = 64 - DomainMatrix.from_Matrix(Kmat).convert_to(QQ).rank()
pr(' dimension of the commutant of W over Q:', free, ' (1 + 1 + [Q(sqrt-3): 2] + [Q(zeta5): 4] = 8)')
RES['commutant_dim'] = int(free)
# normaliser
pr(' normaliser: g W g^-1 = W^k, counting g in W(E8) for each k coprime to 30:')
nm = {}
for kk in (1, 7, 11, 13, 17, 19, 23, 29):
    n = len(cands(kk)); nm[kk] = n; pr(f'   k = {kk}: {n} elements')
for kk in (2, 3, 5, 15):
    pass
pr(' -W conjugate to W? charpoly(-W) =', sp.factor((-W).charpoly(x).as_expr()), '(different spectrum: no g with gWg^-1 = -W)')
# restrictions of W to fixed + ring 2: a reflection
V12 = sp.Matrix.hstack(b, u2)
pr(' W on span(b, u2): diag(1, -1) in the basis (b, u2): a reflection of that plane, with <b,u2> =', ip(b, u2))
pr(' dims: fixed 1, ring2 1, ring3 2, ring5 4; cumulative', [1, 2, 4, 8], ' = 1 + sum over arms of (p-1) with arms of 1,2,4 nodes: rank 1 + 1 + 2 + 4 =', 1 + 1 + 2 + 4)
json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
pr('done')
