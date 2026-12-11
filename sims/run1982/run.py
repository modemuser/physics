"""Run 1982: what is still by hand in the masses, looked for in the algebra: the kept sector (n = +i or -i) and which joining pair holds X.
Exact (integers, Fractions, sympy). Tick's-frame labels, standard order, one colour, bracket sign the standard one. The preamble (Lift, Tits' lift, sector_basis, tables) is run 1979's
(run 1968's, run 1966's), copied. Writes only into this folder."""
import sys, os, json, itertools, random, math
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
from fractions import Fraction as Fr
from collections import Counter, defaultdict
import numpy as np
import sympy as sp
from physics import e8, tick, labels
from physics.e8 import ROOTS, INDEX, CARTAN, act, neg, inner

LOG = []
def say(*a):
    s = ' '.join(str(x) for x in a); print(s); LOG.append(s); sys.stdout.flush()
def add(a, b): return tuple(x + y for x, y in zip(a, b))
def sub(a, b): return tuple(x - y for x, y in zip(a, b))
ZERO = (0,) * 8
TL = {r: labels.tick_frame_label(r) for r in ROOTS}
OL = {r: labels.old_label(r) for r in ROOTS}
def ginv(g):
    Ci = np.array(e8.exact_inverse(CARTAN.tolist()), dtype=object)
    M = Ci.dot(g.T.astype(object)).dot(CARTAN.astype(object))
    return np.array([[int(x) for x in row] for row in M], dtype=np.int64)
gN = np.array(json.load(open(os.path.join(ROOT, 'sims/run1937/results.json')))['gN_matrix'], dtype=np.int64)
OLD = {r: OL[act(gN, r)] for r in ROOTS}
BVEC = tick.day_vector()
PN = ['1', '2', '3', '4', 'X']; IDX = {n: i for i, n in enumerate(PN)}
def places(r):
    tl = TL[r].generation
    if tl is None: return ()
    if tl[0] == '1': return (PN[tl[1]],)
    if tl[0] == '2': return tuple(sorted((PN[i] for i in tl[1]), key=IDX.get))
    return (PN[tl[1]], PN[tl[2]])                       # mover p>q
SHORT = {'e^c': 'e', 'ebar': 'eb', 'L': 'L', 'Lbar': 'Lb', 'Q': 'Q', 'Qbar': 'Qb', 'u^c': 'uc', 'ubar(u)': 'ub', 'd^c': 'dc', 'dbar': 'db', 'nu^c/singlet': 'N'}
def nm(r):
    k = TL[r].kind
    if k in ('W', 'X', 'gluon'): return k
    p = places(r)
    if k == 'nu^c/singlet': return 'N' + p[0] + '>' + p[1]
    s = SHORT[k]
    if k in ('L', 'Lbar'): s += '0' if TL[r].charge == 0 else ('-' if TL[r].charge < 0 else '+')
    return s + ''.join(p)
def cls(r):
    k = TL[r].kind
    return 'gauge' if k in ('W', 'X', 'gluon') else 'mover' if k == 'nu^c/singlet' else 'matter'
def ckey(r):
    y = labels._y(r, labels.CS5)[:3]; m = sum(y) / 3
    return tuple(int(3 * (x - m)) for x in y)
MOV = {places(r): r for r in ROOTS if cls(r) == 'mover'}
PAIRS = [tuple(c) for c in itertools.combinations(PN, 2)]
L0 = {places(r): r for r in ROOTS if TL[r].kind == 'L' and TL[r].charge == 0}
LB0 = {p: neg(r) for p, r in L0.items()}
CHI = {places(r)[0]: r for r in ROOTS if TL[r].kind == 'e^c'}
assert len(MOV) == 20 and len(L0) == 10 and all(inner(r, BVEC) == -6 * TL[r].Y for r in ROOTS)

# ---- the sign of the bracket (run 1959) -----------------------------------------------------------
ADJ = [(i, j) for i in range(8) for j in range(8) if i != j and CARTAN[i][j] == -1]
def make_eps(rank_of_node, flip=None):
    first = [(i, j) for (i, j) in ADJ if rank_of_node[i] < rank_of_node[j]]
    def eps(a, b):
        n = sum(a[i] * b[i] for i in range(8)) + sum(a[i] * b[j] for i, j in first)
        s = -1 if n % 2 else 1
        if flip is not None:
            c = add(a, b); s *= flip[a] * flip[b] * (flip[c] if c in flip else 1)
        return s
    return eps
EPS0 = make_eps(list(range(8)))
def sector_rows(charge, colour, gauge=False):
    rs = [r for r in ROOTS if TL[r].charge == charge and ckey(r) == colour and (gauge or cls(r) != 'gauge')]
    return sorted(rs, key=lambda r: (TL[r].kind, len(places(r)), [IDX[p] for p in places(r)]))
COLS3 = sorted(set(ckey(r) for r in ROOTS if TL[r].kind == 'Q'))
C0 = (0, 0, 0); C1 = COLS3[0]
SECT = {'lepton (charge +1)': (Fr(1), C0), 'down (charge -1/3, one colour)': (Fr(-1, 3), C1), 'up (charge +2/3, one colour)': (Fr(2, 3), C1), 'neutral': (Fr(0), C0)}
def frank(Mx, want_null=False):
    """Exact rank (and a basis of the right kernel) of a matrix of rationals, by Fractions."""
    A = [[Fr(int(sp.numer(x)), int(sp.denom(x))) for x in Mx.row(i)] for i in range(Mx.rows)]
    n, m = Mx.rows, Mx.cols; piv = []; r = 0
    for c in range(m):
        pr = next((i for i in range(r, n) if A[i][c] != 0), None)
        if pr is None: continue
        A[r], A[pr] = A[pr], A[r]; pv = A[r][c]; A[r] = [x / pv for x in A[r]]
        for i in range(n):
            if i != r and A[i][c] != 0:
                f = A[i][c]; A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        piv.append(c); r += 1
        if r == n: break
    if not want_null: return r
    free = [c for c in range(m) if c not in piv]; K = []
    for fc in free:
        vec = [Fr(0)] * m; vec[fc] = Fr(1)
        for i, pc in enumerate(piv): vec[pc] = -A[i][fc]
        K.append(vec)
    return r, K

PRIMES = [p for p in range(101, 2000) if all(p % q for q in range(2, 45))]
from physics.e8 import S as REFL, THETA, I8
PAIRS_M1 = [(a, b) for a in ROOTS for b in ROOTS if inner(a, b) == -1]          # a + b is a root
NEU = sector_rows(Fr(0), C0)
assert len(NEU) == 40 and len(PAIRS_M1) == 240 * 56
gNi = ginv(gN)
Wm = tick.tick_matrix()
a_, b_, c_, d_, e_ = sp.symbols('a b c d e', real=True)
c1_, c2_, c3_ = sp.symbols('c1 c2 c3', real=True)
xx = sp.Symbol('x'); zz = sp.Symbol('z')
def rou(m, k): return sp.nsimplify(sp.cos(2 * sp.pi * sp.Rational(k, m)) + sp.I * sp.sin(2 * sp.pi * sp.Rational(k, m)))
LAMNAME = {sp.Integer(1): '1', sp.Integer(-1): '-1', sp.I: 'i', -sp.I: '-i', rou(3, 1): 'w', rou(3, 2): 'w*'}
def lname(l): return LAMNAME.get(sp.nsimplify(l), str(l))

class Lift:
    """A signed permutation of the 240 root vectors: n E_r = c(r) E_{w r}."""
    def __init__(self, img): self.img = img
    def __mul__(self, o): return Lift({r: (c * self.img[w][0], self.img[w][1]) for r, (c, w) in o.img.items()})
    def __eq__(self, o): return self.img == o.img
    def is_one(self): return all(c == 1 and w == r for r, (c, w) in self.img.items())
    def power(self, n):
        out = IDL
        for _ in range(n): out = self * out
        return out
    def inv(self): return Lift({w: (c, r) for r, (c, w) in self.img.items()})
    def order(self, cap=400):
        X = self
        for n in range(1, cap):
            if X.is_one(): return n
            X = self * X
        raise ValueError
    def perm_order(self, cap=400):
        X = self
        for n in range(1, cap):
            if all(w == r for r, (c, w) in X.img.items()): return n
            X = self * X
    def orbits(self, states):
        """[(list of roots r_0..r_{L-1}, list of signs c_j with n E_{r_j} = c_j E_{r_{j+1}})]"""
        seen, out = set(), []
        for r in states:
            if r in seen: continue
            orb, cs, x = [], [], r
            while True:
                orb.append(x); seen.add(x); c, y = self.img[x]; cs.append(c); x = y
                if x == r: break
            out.append((orb, cs))
        return out
    def apply(self, vec):
        out = defaultdict(int)
        for r, v in vec.items():
            c, w = self.img[r]; out[w] += c * v
        return dict(out)
IDL = Lift({r: (1, r) for r in ROOTS})
def sgm(eps, r): return eps(r, neg(r))                    # Killing form of E_r with E_{-r}; [E_r, E_{-r}] = sgm(r) r
def tits(beta, eps):
    """n = exp(ad e) exp(-ad f) exp(ad e), e = E_beta, f = sgm(beta) E_{-beta} ([e, f] = the coroot)."""
    sb, nb, img = sgm(eps, beta), neg(beta), {}
    for g in ROOTS:
        ip = inner(g, beta)
        if ip == 0: img[g] = (1, g)
        elif abs(ip) == 2: img[g] = (-sb, neg(g))
        elif ip == -1: img[g] = (eps(beta, g), add(g, beta))
        else: img[g] = (-sb * eps(nb, g), add(g, nb))
    return Lift(img)
def is_auto(L, eps):
    return all(L.img[a][0] * L.img[b][0] * eps(L.img[a][1], L.img[b][1]) == eps(a, b) * L.img[add(a, b)][0] for a, b in PAIRS_M1) and \
           all(L.img[r][0] * L.img[neg(r)][0] * sgm(eps, L.img[r][1]) == sgm(eps, r) and L.img[neg(r)][1] == neg(L.img[r][1]) for r in ROOTS)
def form(rows, cols, phi, eps):
    """B(psi, psi') = Killing([psi, psi'], H), H = sum phi_r E_r:  entry (a, b) = eps(a, b) sgm(r) phi_r, r = -(a + b)."""
    F = sp.zeros(len(rows), len(cols))
    for i, a in enumerate(rows):
        for j, b in enumerate(cols):
            if inner(a, b) == -1:
                r = neg(add(a, b))
                if r in phi: F[i, j] = eps(a, b) * sgm(eps, r) * phi[r]
    return F
def conj_field(phi, eps): return {neg(r): -sgm(eps, r) * v for r, v in phi.items()}    # the compact form's conjugation E_r -> -sgm(r) E_{-r}
def sector_basis(lifts, states):
    """Simultaneous eigenvectors of commuting lifts [(Lift, order)] on the span of the states: [(labels, {root: coefficient})], orthonormal."""
    out, seen = [], set()
    for r in states:
        if r in seen: continue
        orb, fr = {r}, [r]
        while fr:
            x = fr.pop()
            for L, _ in lifts:
                y = L.img[x][1]
                if y not in orb: orb.add(y); fr.append(y)
        seen |= orb
        for ks in itertools.product(*[range(m) for _, m in lifts]):
            v = {r: sp.Integer(1)}
            for (L, m), k in zip(lifts, ks):
                lam, acc, cur = rou(m, k), defaultdict(int), dict(v)
                for j in range(m):
                    for x, cf in cur.items(): acc[x] += lam ** (-j) * cf / m
                    cur = L.apply(cur)
                v = {x: sp.nsimplify(sp.expand(cf)) for x, cf in acc.items()}
                v = {x: cf for x, cf in v.items() if cf != 0}
            if v:
                nrm = sp.sqrt(sp.nsimplify(sp.expand(sum(cf * sp.conjugate(cf) for cf in v.values()))))
                out.append((tuple(rou(m, k) for (_, m), k in zip(lifts, ks)), {x: sp.nsimplify(sp.expand(cf / nrm)) for x, cf in v.items()}))
    assert len(out) == len(states), (len(out), len(states))
    return out
def proj(F, rows, cols, rvecs, cvecs):
    ri = {r: i for i, r in enumerate(rows)}; ci = {r: i for i, r in enumerate(cols)}
    M = sp.zeros(len(rvecs), len(cvecs))
    for p, (_, v) in enumerate(rvecs):
        for q, (_, u) in enumerate(cvecs):
            M[p, q] = sp.expand(sum(cv * F[ri[x], ci[y]] * cu for x, cv in v.items() for y, cu in u.items() if F[ri[x], ci[y]] != 0))
    return M
def spec(M):
    """mass^2 polynomial: charpoly of M M^dagger (rows side), factored."""
    if M.rows == 0: return sp.Integer(1)
    G = (M * M.H).applyfunc(lambda t: sp.expand(sp.simplify(t)))
    return sp.factor(sp.expand(G.charpoly(xx).as_expr()))
def keep(vecs, labels): return [(l, v) for l, v in vecs if tuple(lname(t) for t in l) in labels]
def labs(vecs): return [','.join(lname(t) for t in l) + ':' + '+'.join(sorted(nm(x) for x in v)) for l, v in vecs]
def crank(M): return sp.Matrix(M).rank()

# =====================================================================================================
# run 1968's own part
# =====================================================================================================
import time
T0 = time.time()
eps = EPS0
v_, M_ = sp.symbols('v M', real=True)
QU = sorted([r for r in ROOTS if TL[r].kind == 'Q' and TL[r].charge == Fr(2, 3) and ckey(r) == C1], key=lambda r: IDX[places(r)[0]])
UC = sorted([neg(r) for r in ROOTS if TL[r].kind == 'ubar(u)' and ckey(r) == C1], key=lambda r: IDX[places(r)[0]])
QD = sorted([r for r in ROOTS if TL[r].kind == 'Q' and TL[r].charge == Fr(-1, 3) and ckey(r) == C1], key=lambda r: IDX[places(r)[0]])
DC = sorted([neg(r) for r in ROOTS if TL[r].kind == 'dbar' and TL[r].charge == Fr(-1, 3) and ckey(r) == C1], key=lambda r: [IDX[p] for p in places(r)])
EC = [CHI[k] for k in PN]
LM = sorted([neg(r) for r in ROOTS if TL[r].kind == 'Lbar' and TL[r].charge == Fr(1)], key=lambda r: [IDX[p] for p in places(r)])
assert len(QU) == len(UC) == len(QD) == 5 and len(DC) == len(LM) == 10
def tables(phiB):
    ph0 = conj_field(phiB, eps)
    return form(QU, UC, phiB, eps), form(QD, DC, ph0, eps), form(EC, LM, ph0, eps)
def mirror(i, j): return tits(MOV[(i, j)], eps)
KSYM = {p: sp.Symbol('k' + ''.join(p), real=True) for p in PAIRS}
UALL, DALL, EALL = tables({LB0[p]: KSYM[p] for p in PAIRS})

# =====================================================================================================
# run 1979's own part
# =====================================================================================================
import time
import physics.frame as FR
from physics.e8 import reflection
T0 = time.time()
v_, M_ = sp.symbols('v M', real=True)
QU = sorted([r for r in ROOTS if TL[r].kind == 'Q' and TL[r].charge == Fr(2, 3) and ckey(r) == C1], key=lambda r: IDX[places(r)[0]])
UC = sorted([neg(r) for r in ROOTS if TL[r].kind == 'ubar(u)' and ckey(r) == C1], key=lambda r: IDX[places(r)[0]])
QD = sorted([r for r in ROOTS if TL[r].kind == 'Q' and TL[r].charge == Fr(-1, 3) and ckey(r) == C1], key=lambda r: IDX[places(r)[0]])
DC = sorted([neg(r) for r in ROOTS if TL[r].kind == 'dbar' and TL[r].charge == Fr(-1, 3) and ckey(r) == C1], key=lambda r: [IDX[p] for p in places(r)])
EC = [CHI[k] for k in PN]
LM = sorted([neg(r) for r in ROOTS if TL[r].kind == 'Lbar' and TL[r].charge == Fr(1)], key=lambda r: [IDX[p] for p in places(r)])
def tables(phiB):
    ph0 = conj_field(phiB, eps)
    return form(QU, UC, phiB, eps), form(QD, DC, ph0, eps), form(EC, LM, ph0, eps)
def mirror(i, j): return tits(MOV[(i, j)], eps)
KSYM = {p: sp.Symbol('k' + ''.join(p), real=True) for p in PAIRS}
UALL, DALL, EALL = tables({LB0[p]: KSYM[p] for p in PAIRS})
def gname(vec):
    ps = sorted(set(tuple(places(x)) for x in vec), key=lambda t: [IDX[q] for q in t])
    return '(' + '~'.join(''.join(p) for p in ps) + ')' if len(ps) > 1 else ''.join(ps[0])
def cl(M): return M.applyfunc(lambda t: sp.factor(sp.simplify(t)))
def subsK(M, phi): return M.subs({KSYM[p]: phi.get(p, 0) for p in PAIRS}, simultaneous=True)
def spec(M):
    if M.rows == 0: return sp.Integer(1)
    G = (M * M.H).applyfunc(lambda t: sp.expand(sp.simplify(t)))
    return sp.factor(sp.expand(G.charpoly(xx).as_expr()))

# =====================================================================================================
# run 1982's own part
# =====================================================================================================
import time
T0 = time.time()
RL_ = list(ROOTS); RIDX = {r: i for i, r in enumerate(RL_)}
def I8t(k): return tuple(int(v) for v in I8[k - 1])
def to_arr(L):
    p = np.array([RIDX[L.img[r][1]] for r in RL_], dtype=np.int16); s = np.array([L.img[r][0] for r in RL_], dtype=np.int8)
    return p, s
def mulA(g, h): return (g[0][h[0]], (h[1] * g[1][h[0]]).astype(np.int8))        # g after h
def keyA(g): return g[0].tobytes() + g[1].tobytes()
ONE = (np.arange(240, dtype=np.int16), np.ones(240, dtype=np.int8))

say('Run 1982. What is still by hand in the masses: the kept sector of a lifted mirror, and the joining pair holding X. Exact; tick\'s-frame labels; one colour; standard bracket sign.')
n14, n23 = mirror('1', '4'), mirror('2', '3')
U2 = (1, 2, 2, 3, 2, 2, 1, 1); assert U2 in INDEX
h2 = tits(U2, eps)
s_th, s8, s7 = tits(tuple(THETA), eps), tits(I8t(8), eps), tits(I8t(7), eps)
C4L = s_th * s8 * s7                                   # matrix S_theta S_8 S_7 (s_7 first)
C4m = tick.turn_of_four()
assert all(C4L.img[r][1] == act(C4m, r) for r in ROOTS)
LW = IDL
for k in tick.STANDARD_ORDER:
    beta = tuple(THETA) if k == 0 else I8t(k)
    LW = tits(beta, eps) * LW
assert all(LW.img[r][1] == act(Wm, r) for r in ROOTS)
W6, W15 = LW.power(6), LW.power(15)
b7, b8 = act(gNi, I8t(7)), act(gNi, I8t(8))
LT = tits(b7, eps) * tits(b8, eps)
RLf = n14 * n23
NAMED = {'n14': n14, 'n23': n23, 'h2': h2, 'C4': C4L, 'tick': LW, 'W^6': W6, 'W^15': W15, 'turn3': LT, 'R=n14n23': RLf}
say('\n=== 1. The lifts and their orders (on the 240 root vectors; the Weyl part on the Cartan is a function of the root permutation, so this is the order on the 248) ===')
for nmL, L in NAMED.items():
    say(f'  {nmL}: automorphism {is_auto(L, eps)}; order {L.order()}; order on the roots {L.perm_order()}; fixes {sum(1 for r in ROOTS if L.img[r][1] == r)} roots')
refl_u2 = np.eye(8, dtype=np.int64) - np.outer(np.array(U2), np.array(U2) @ CARTAN)
say('  W^15 on the roots is the reflection in u2:', all(W15.img[r][1] == act(refl_u2, r) for r in ROOTS), '; h2 == lifted W^15 as lifts:', h2 == W15, '; same on the roots:', all(h2.img[r][1] == W15.img[r][1] for r in ROOTS),
    '; sign ratios h2/W15:', dict(Counter(h2.img[r][0] * W15.img[r][0] for r in ROOTS)))
say('  C4^4 signs:', dict(Counter(C4L.power(4).img[r][0] for r in ROOTS)), '; (lifted tick)^30 signs:', dict(Counter(LW.power(30).img[r][0] for r in ROOTS)), '; h2^2 signs:', dict(Counter(h2.power(2).img[r][0] for r in ROOTS)), '; n14^2 signs:', dict(Counter(n14.power(2).img[r][0] for r in ROOTS)))
say('  pairs: commute as lifts / commute on the roots:')
names = list(NAMED)
for i, a in enumerate(names):
    for b in names[i + 1:]:
        A, B = NAMED[a], NAMED[b]
        say(f'     {a:9s} {b:9s} {A * B == B * A} / {all((A * B).img[r][1] == (B * A).img[r][1] for r in ROOTS)}')
say(f'  [{time.time() - T0:.0f} s]')

# ------------------------------------------------------------------ 2. conjugation of the mirrors
say('\n=== 2. Does a named element carry a mirror to its inverse? g n g^-1 against n, n^-1 (as lifts) and against n^k on the roots ===')
two = [(n14, 4), (n23, 4)]
GEL = {'h2 (Tits lift of u2)': h2, 'W^15 (lifted tick^15)': W15, 'C4 (lifted)': C4L, 'C4^-1': C4L.inv(), 'C4^2': C4L.power(2), 'tick (lifted)': LW, 'W^6': W6, 'turn3': LT, 'R=n14n23': RLf}
def rel(g, n):
    c = g * n * g.inv()
    if c == n: return 'n'
    if c == n.inv(): return 'n^-1'
    if c == n.power(2): return 'n^2'
    if all(c.img[r][1] == n.img[r][1] for r in ROOTS): return 'n up to signs'
    if all(c.img[r][1] == n.inv().img[r][1] for r in ROOTS): return 'n^-1 up to signs'
    return 'neither (conjugate is a different element; moves ' + str(sum(1 for r in ROOTS if c.img[r][1] != n.img[r][1])) + ' roots differently)'
for nmg, g in GEL.items():
    say(f'  {nmg:24s}  g n14 g^-1 = {rel(g, n14):28s}  g n23 g^-1 = {rel(g, n23)}')
say(f'  [{time.time() - T0:.0f} s]')
# the sectors: eigenvalues (lambda_14, lambda_23)
secs = {k: sector_basis(two, st) for k, st in (('QU', QU), ('UC', UC), ('QD', QD), ('DC', DC), ('EC', EC), ('LM', LM))}
def sec_name(l): return tuple(lname(t) for t in l)
def nmc(x): return nm(x) + ('[%s]' % TL[x].charge if TL[x].kind in ('Q', 'Qbar', 'L', 'Lbar', 'dbar', 'ubar(u)') else '')
def kind_places(v): return '+'.join(sorted(nmc(x) for x in v))
def eigen_of(v, nmats):
    out = []
    for L, _ in nmats:
        w = L.apply(v); res = None
        for lam in (sp.Integer(1), sp.Integer(-1), sp.I, -sp.I):
            if all(sp.expand(w.get(x, 0) - lam * v.get(x, 0)) == 0 for x in set(w) | set(v)): res = lname(lam); break
        out.append(res)
    return tuple(out)
say('\n  where the image of a kept Q state (sector i of its mirror) goes under g: (eigenvalues of n14, n23 of the image; kind and places of the image)')
for kind, lst in (('Q(2/3)', 'QU'), ('Q(-1/3)', 'QD')):
    for l, v in secs[lst]:
        if sec_name(l) not in (('i', '1'), ('1', 'i')): continue
        say(f'   {kind} state {sec_name(l)} = {kind_places(v)}')
        for nmg, g in GEL.items():
            w = g.apply(v)
            say(f'        under {nmg:24s} -> eigenvalues {eigen_of(w, two)}  support: {kind_places({x: c for x, c in w.items() if c != 0})}')
say('  and a kept u^c state (sector -i) under the same:')
for l, v in secs['UC']:
    if sec_name(l) not in (('-i', '1'), ('1', '-i')): continue
    say(f'   u^c state {sec_name(l)} = {kind_places(v)}')
    for nmg, g in GEL.items():
        w = g.apply(v)
        say(f'        under {nmg:24s} -> eigenvalues {eigen_of(w, two)}  support: {kind_places({x: c for x, c in w.items() if c != 0})}')
say(f'  [{time.time() - T0:.0f} s]')

# ------------------------------------------------------------------ 3. the group generated, and fixed spaces
say('\n=== 3. The group generated by n14, n23, h2, the lifted C4, the lifted W^6 (signed permutations of the 240 root vectors) ===')
from sympy.combinatorics import Permutation, PermutationGroup
def to_perm480(L):
    p, s = to_arr(L); img = [0] * 480
    for i in range(240):
        j = int(p[i]); c = int(s[i])
        img[2 * i] = 2 * j + (0 if c == 1 else 1); img[2 * i + 1] = 2 * j + (1 if c == 1 else 0)
    return Permutation(img)
GENS = {'n14': n14, 'n23': n23, 'h2': h2, 'C4': C4L, 'W^6': W6}
Gp = PermutationGroup([to_perm480(L) for L in GENS.values()])
ordG = Gp.order(); say(f'  order of the group on the 480 signed points (= on the 248 modulo the Cartan part, which is a function of the root permutation): {ordG}')
Gp_roots = PermutationGroup([Permutation([int(i) for i in to_arr(L)[0]]) for L in GENS.values()])
say(f'  order of the same group acting on the 240 roots only (the Weyl group part): {Gp_roots.order()}')
for extra in ({'with W^15 lift': W15}, {'with the lifted tick': LW}, {'with turn3': LT}):
    k, L = list(extra.items())[0]
    G2 = PermutationGroup([to_perm480(X) for X in list(GENS.values()) + [L]])
    say(f'  {k}: order {G2.order()}; roots only: {PermutationGroup([Permutation([int(i) for i in to_arr(X)[0]]) for X in list(GENS.values()) + [L]]).order()}')
say(f'  [{time.time() - T0:.0f} s]')

# ---- (a) a proof-sized remark: fixed spaces of signed permutations are real; the sector vectors are not
say('\n  Remark (computed on the nose below): a signed permutation g of the root vectors is a matrix of integers, so each eigenspace for a REAL eigenvalue (1, -1) is closed under complex conjugation.')
say('  The sector vectors of a mirror are E_r +- i c E_w: complex conjugates of each other. So a fixed space (eigenvalue 1) of any element of the group contains the sector +i of a split pair only together with the sector -i.')
say('  Only an eigenvalue i or -i of some element can pick one sector; the element n itself does that, and by construction.')
# the named torus (sign) elements: squares of the ten mirrors' lifts and of the movers (chi_beta(g) = (-1)^<g,beta>)
say('\n  Sign elements (squares of lifted mirrors, torus elements of order 2) and what they do to n14 and n23:')
def relT(t, n): return rel(t, n)
MIRR = {}
for p in PAIRS:
    MIRR[''.join(p)] = mirror(*p)
for nmm, Lm in MIRR.items():
    t = Lm * Lm
    r14, r23 = rel(t, n14), rel(t, n23)
    say(f'   ({nmm})^2: sign -1 on {sum(1 for r in ROOTS if t.img[r][0] == -1)} roots;  t n14 t^-1 = {r14};  t n23 t^-1 = {r23}')
for nmg, g in (('C4^4', C4L.power(4)), ('h2^2', h2.power(2)), ('(lifted tick)^15 squared', W15.power(2))):
    say(f'   {nmg}: sign -1 on {sum(1 for r in ROOTS if g.img[r][0] == -1)} roots; g n14 g^-1 = {rel(g, n14)}; g n23 g^-1 = {rel(g, n23)}')
# a flipping element for both: find among the squares of the movers' lifts, a product
flip_names = []
for nmm, Lm in MIRR.items():
    t = Lm * Lm
    if rel(t, n14) == 'n^-1' and rel(t, n23) == 'n^-1': flip_names.append(nmm)
say('  squares of mirrors that carry BOTH n14 and n23 to their inverses:', flip_names)
tF = None
if flip_names:
    tF = MIRR[flip_names[0]] * MIRR[flip_names[0]]
    say(f'  take t = ({flip_names[0]})^2. Where it sends the kept sectors:')
    for lst in ('QU', 'UC', 'QD', 'DC', 'EC', 'LM'):
        sw = Counter()
        for l, v in secs[lst]:
            w = tF.apply(v); sw[(sec_name(l), eigen_of(w, two))] += 1
        say(f'     {lst}: (sector -> sector of the image) counts {dict(sw)}')
    say('     so t takes (Q: +i, u^c: -i) to (Q: -i, u^c: +i), kind by kind and place by place; it is an automorphism of the bracket, so it carries the table of one choice to the table of the other.')
say(f'  [{time.time() - T0:.0f} s]')

# ---- (b) search: elements of the lifted group (word of length <= 3 in the five generators and inverses, times a sign element) with eigenvectors among the sector vectors
say('\n  Search: g = t w, w a word of length <= 3 in {n14, n23, h2, C4, W^6} and inverses (10 letters, 1111 words), t one of the 256 sign elements (-1)^<., lambda>.')
VEC = {}
for lst, tag in (('QU', 'q'), ('UC', 'u')):
    for l, v in secs[lst]:
        VEC[(tag, sec_name(l))] = v
vecs = {k: np.zeros(240, dtype=complex) for k in VEC}
for k, v in VEC.items():
    for x, cf in v.items(): vecs[k][RIDX[x]] = complex(sp.N(cf))
SUPP = {k: set(int(i) for i in np.nonzero(vecs[k])[0]) for k in vecs}
VN = {('q', ('i', '1')): 'q14+', ('q', ('-i', '1')): 'q14-', ('q', ('1', 'i')): 'q23+', ('q', ('1', '-i')): 'q23-', ('q', ('1', '1')): 'qX',
      ('u', ('i', '1')): 'u14+', ('u', ('-i', '1')): 'u14-', ('u', ('1', 'i')): 'u23+', ('u', ('1', '-i')): 'u23-', ('u', ('1', '1')): 'uX'}
assert set(VN) == set(vecs), (set(VN) ^ set(vecs))
gensA = {k: to_arr(L) for k, L in GENS.items()}
def inv_arr(g):
    p, s = g; q = np.empty_like(p); q[p] = np.arange(240, dtype=np.int16); return (q, s[q].astype(np.int8))
letters = {}
for k, g in gensA.items(): letters[k] = g; letters[k + '^-1'] = inv_arr(g)
words = {'1': ONE}
frontier = {'1': ONE}
for depth in range(3):
    nf = {}
    for wn, w in frontier.items():
        for ln, l in letters.items():
            nf[(wn + ' ' if wn != '1' else '') + ln] = mulA(l, w)
    words.update(nf); frontier = nf
uniq = {}
for wn, w in words.items(): uniq.setdefault(keyA(w), (wn, w))
say(f'  {len(words)} words, {len(uniq)} distinct elements')
# the sign elements: lambda in {0,1}^8
tor = []
for lam in itertools.product((0, 1), repeat=8):
    s = np.array([(-1) ** sum(l * x for l, x in zip(lam, r)) for r in RL_], dtype=np.int8)
    tor.append((lam, (np.arange(240, dtype=np.int16), s)))
def apply_arr(g, v):
    w = np.zeros(240, dtype=complex); w[g[0]] = g[1] * v; return w
MU = {1: '1', -1: '-1', 1j: 'i', -1j: '-i'}
hits = defaultdict(list); nel = 0
n14A, n23A = to_arr(n14), to_arr(n23)
def eq(a, b): return (a[0] == b[0]).all() and (a[1] == b[1]).all()
for key, (wn, w) in uniq.items():
    okv = [k for k in vecs if set(int(w[0][i]) for i in SUPP[k]) == SUPP[k]]
    if len(okv) < 4: continue
    for lam, t in tor:
        g = mulA(t, w); nel += 1
        ev = {}
        for k in okv:
            im = apply_arr(g, vecs[k]); mu = np.vdot(vecs[k], im) / np.vdot(vecs[k], vecs[k])
            if abs(im - mu * vecs[k]).max() < 1e-9: ev[VN[k]] = round(mu.real) if abs(mu.imag) < 1e-9 else (1j if mu.imag > 0 else -1j)
        for mu in (1, -1, 1j, -1j):
            S = frozenset(k for k, m in ev.items() if m == mu)
            sp_ = frozenset(k for k in S if k not in ('qX', 'uX'))
            if sp_ in (frozenset({'q14+', 'q23+', 'u14-', 'u23-'}), frozenset({'q14-', 'q23-', 'u14+', 'u23+'})):
                hits[(MU[mu], tuple(sorted(sp_)))].append((wn, lam))
say(f'  elements tested (those that keep the supports of at least four of the ten sector vectors): {nel}')
say('  elements with a common eigenvalue mu on exactly {q14^s, q23^s, u14^-s, u23^-s} among the split-pair vectors (X vectors ignored):')
if not hits: say('     none')
for (mu, sset), L in sorted(hits.items()):
    exs = sorted(set(L), key=lambda z: (len(z[0]), z[0]))[:3]
    say(f'     mu = {mu}, vectors {sset}: {len(L)} elements; shortest words: {[(w_, "".join(map(str, l_))) for w_, l_ in exs]}')
say(f'  [{time.time() - T0:.0f} s]')
say('  distinct permutation parts among those hits (words):', sorted(set(w_ for L in hits.values() for w_, l_ in L)))

# ---- (c) why opposite, why a sector: the table in the full sector basis
say('\n=== 3c. The up-type table in the FULL sector basis (all five Q and all five u^c vectors): which (Q sector, u^c sector) pairs are coupled; is the amount fixed by the mirrors ===')
JS = [('1', '4'), ('2', '3'), ('1', 'X'), ('4', 'X'), ('2', 'X'), ('3', 'X'), ('1', '2'), ('1', '3'), ('2', '4'), ('3', '4')]
def fieldlift(L, phi): return {L.img[r][1]: L.img[r][0] * v for r, v in phi.items()}
def lab2(l): return ''.join(lname(t) + ',' for t in l)[:-1]
numvals = {a_: sp.Integer(2), b_: sp.Integer(3), v_: sp.Integer(5)}
sQ = sector_basis(two, QU); sU = sector_basis(two, UC)
for J in JS:
    phi = {LB0[('1', '4')]: a_, LB0[('2', '3')]: b_}; phi[LB0[J]] = v_                # as run 1979: the amount on J is v (it replaces a or b when J is a mirror pair)
    fixed = all(fieldlift(n, phi) == phi for n in (n14, n23))
    Fm = form(QU, UC, phi, eps).subs(numvals)
    Mx = proj(Fm, QU, UC, sQ, sU)
    coup = defaultdict(int)
    for p, (lq, _) in enumerate(sQ):
        for q, (lu, _) in enumerate(sU):
            if sp.simplify(Mx[p, q]) != 0: coup[(lab2(lq), lab2(lu))] += 1
    opp = None if True else all(all(lname(x) == lname(1 / y) for x, y in zip(*[lq, lu])) for (lq_, lu_) in coup for lq, lu in [(tuple(sp.nsimplify(x) for x in ()), ())]) if False else None
    say(f'  J = {"".join(J)}: field fixed by both lifted mirrors: {fixed}; full 5 x 5 table rank {crank(Mx)}; coupled (Q sector ; u^c sector): {dict(sorted(coup.items()))}')
say(f'  [{time.time() - T0:.0f} s]')

say('\n=== 3d. All 16 sign choices (Q: s14, s23; u^c: t14, t23 each +-i; the kept states are (s14,1), (1,s23), (1,1)): rank of the 3 x 3 up table, generic amounts a=2, b=3, v=5, joining root on each of the ten pairs ===')
def kset2(s1, s2): return {(s1, '1'), ('1', s2), ('1', '1')}
SG = ('i', '-i')
res3d = {}
Ffull = {}
for J in JS:
    phi = {LB0[('1', '4')]: a_, LB0[('2', '3')]: b_}; phi[LB0[J]] = v_
    Ffull[J] = form(QU, UC, phi, eps).subs(numvals)
rows3d = []
for s1, s2, t1, t2 in itertools.product(SG, SG, SG, SG):
    Qk = keep(sQ, kset2(s1, s2)); Uk = keep(sU, kset2(t1, t2))
    rk = []
    for J in JS: rk.append(crank(proj(Ffull[J], QU, UC, Qk, Uk)))
    res3d[(s1, s2, t1, t2)] = rk
    say(f'  Q:({s1:>2},{s2:>2}) u^c:({t1:>2},{t2:>2}): ranks over J = {[("".join(J), r) for J, r in zip(JS, rk)]}')
say('  choices giving rank 3 at J = 1X, 4X, 2X, 3X:', [k for k, rk in res3d.items() if all(rk[i] == 3 for i in (2, 3, 4, 5))])
say('  choices giving rank 3 at J = 1X only/any J:', {k: [''.join(J) for J, r in zip(JS, rk) if r == 3] for k, rk in res3d.items() if 3 in rk})
say(f'  [{time.time() - T0:.0f} s]')

# ---- the full 5 x 5 table (no sector kept), and the kept 3 x 3, at J = 1X, 2X (symbolic amounts)
say('\n=== 3e. The up-type table with no sector kept (all five Q, all five u^c, in the sector basis) against the kept 3 x 3 block; symbolic a, b, v ===')
for J in (('1', 'X'), ('2', 'X')):
    phi = {LB0[('1', '4')]: a_, LB0[('2', '3')]: b_}; phi[LB0[J]] = v_
    Fm = form(QU, UC, phi, eps)
    Mfull = proj(Fm, QU, UC, sQ, sU)
    Mkept = proj(Fm, QU, UC, keep(sQ, kset2('i', 'i')), keep(sU, kset2('-i', '-i')))
    Mkept2 = proj(Fm, QU, UC, keep(sQ, kset2('-i', '-i')), keep(sU, kset2('i', 'i')))
    say(f'  J = {"".join(J)}: 5 x 5 rank {crank(Mfull.subs(numvals))}; mass^2 polynomial of the 5 x 5: {spec(Mfull)}')
    say(f'       kept 3 x 3 (Q:i, u^c:-i): {spec(Mkept)}   and its conjugate (Q:-i, u^c:i): {spec(Mkept2)}')
say(f'  [{time.time() - T0:.0f} s]')

# ------------------------------------------------------------------ 4. the joining pair
say('\n=== 4. Which joining pair: the ten joining roots (neutral doublet roots L0 on the ten pairs of places) under named elements ===')
JR = {p: L0[p] for p in PAIRS}; JRi = {r: p for p, r in JR.items()}
def pname(p): return ''.join(p)
def where(g_img, p):
    r = g_img(JR[p])
    if r in JRi: return pname(JRi[r])
    return f'{TL[r].kind}{TL[r].charge}{places(r)}'
def fixedJR(g_img): return [pname(p) for p in PAIRS if g_img(JR[p]) == JR[p]]
PT = gNi @ tick.turn_of_three() @ gN
from physics.e8 import reflection
def morder(M):
    X = M.copy()
    for k in range(1, 400):
        if (X == I8).all(): return k
        X = M @ X
def refl_m(b): return reflection(b)
Rmat = refl_m(MOV[('1', '4')]) @ refl_m(MOV[('2', '3')])
named_m = {'C4': C4m, 'C4^-1': np.rint(np.linalg.inv(C4m)).astype(np.int64), 'C4^2': C4m @ C4m, 'tick W': Wm, 'W^2': np.linalg.matrix_power(Wm, 2), 'W^3': np.linalg.matrix_power(Wm, 3), 'W^5': np.linalg.matrix_power(Wm, 5),
           'W^6': np.linalg.matrix_power(Wm, 6), 'W^10': np.linalg.matrix_power(Wm, 10), 'W^15 (half day)': np.linalg.matrix_power(Wm, 15), 'turn of three (run 1966)': PT, 'R = s14 s23': Rmat}
for nmg, M in named_m.items():
    f = lambda r, M=M: act(M, r)
    mp = {pname(p): where(f, p) for p in PAIRS}
    say(f'  {nmg:26s} fixes joining roots on {fixedJR(f)}; images: {mp}')
# the places action: the turn of three and W^6 on the five chi
for nmg in ('turn of three (run 1966)', 'W^6', 'R = s14 s23'):
    M = named_m[nmg]
    say(f'  {nmg}: the five chi go to', {k: (places(act(M, CHI[k]))[0] if TL[act(M, CHI[k])].kind == 'e^c' else TL[act(M, CHI[k])].kind) for k in PN})
# orbits under W^6 and under the turn of three
def orbit_rows(M):
    seen, out = set(), []
    for p in PAIRS:
        if p in seen: continue
        orb, r = [], JR[p]
        while True:
            orb.append(r); seen.add(JRi.get(r, None)); r = act(M, r)
            if r == JR[p]: break
        out.append([pname(JRi[x]) if x in JRi else '?' for x in orb])
    return out
say('  orbits of the ten joining roots under W^6:', orbit_rows(named_m['W^6']), '; under the turn of three:', orbit_rows(named_m['turn of three (run 1966)']), '; under R:', orbit_rows(named_m['R = s14 s23']))
# conjugates of C4 by the elements of the five-cycle group and of the mirror group
say('  C4 conjugated by the tick\'s powers W^k (g = W^k C4 W^-k): fixed joining roots')
for k in (0, 6, 12, 18, 24, 15, 3, 1, 5):
    Wk = np.linalg.matrix_power(Wm, k); Wki = np.rint(np.linalg.inv(Wk)).astype(np.int64)
    Cc = Wk @ C4m @ Wki
    say(f'     k = {k:2d}: fixed {fixedJR(lambda r, M=Cc: act(M, r))}; order {morder(Cc)}')
# search in words of length <= 3 over named letters
letters_m = {'C4': C4m, 'C4^-1': named_m['C4^-1'], 'W': Wm, 'W^-1': np.rint(np.linalg.inv(Wm)).astype(np.int64), 'W^15': named_m['W^15 (half day)'], 'P3': PT, 'P3^-1': np.rint(np.linalg.inv(PT)).astype(np.int64), 'R': Rmat}
for p in PAIRS: letters_m['s' + pname(p)] = refl_m(MOV[p])
JRarr = np.array([JR[p] for p in PAIRS]).T          # 8 x 10
fixsets = defaultdict(list)
frontier = {'1': np.eye(8, dtype=np.int64)}; allw = dict(frontier)
for depth in range(3):
    nf = {}
    for wn, M in frontier.items():
        for ln, Lm_ in letters_m.items(): nf[(wn + ' ' if wn != '1' else '') + ln] = Lm_ @ M
    allw.update(nf); frontier = nf
seenM = {}
for wn, M in allw.items(): seenM.setdefault(M.tobytes(), (wn, M))
for key, (wn, M) in seenM.items():
    img = M @ JRarr
    fx = tuple(pname(p) for i, p in enumerate(PAIRS) if (img[:, i] == JRarr[:, i]).all())
    fixsets[fx].append(wn)
say(f'  words of length <= 3 over C4^+-1, W^+-1, W^15, P3^+-1, R and the ten mirror reflections: {len(allw)} words, {len(seenM)} distinct elements; {len(fixsets)} distinct fixed sets')
for target in ([('1', '4')], [('1', 'X')], [('4', 'X')], [('2', 'X')], [('3', 'X')], [('2', 'X'), ('3', 'X')], [('1', 'X'), ('4', 'X')]):
    tg = tuple(pname(p) for p in target)
    ws = sorted(fixsets.get(tg, []), key=lambda w: (len(w.split()), w))
    say(f'     fixed set exactly {tg}: {len(ws)} elements; shortest words {ws[:4]}')
say(f'  [{time.time() - T0:.0f} s]')
say('  lifted elements on the joining roots (sign with which the root is fixed): C4 on L0[14]:', C4L.img[L0[('1', '4')]][0], C4L.img[L0[('1', '4')]][1] == L0[('1', '4')],
    '; C4^2 on L0[14], L0[2X], L0[3X]:', [(C4L.power(2).img[L0[p]][0], C4L.power(2).img[L0[p]][1] == L0[p]) for p in (('1', '4'), ('2', 'X'), ('3', 'X'))],
    '; turn of three (lift) on L0[4X]:', (LT.img[L0[('4', 'X')]][0], LT.img[L0[('4', 'X')]][1] == L0[('4', 'X')]))
C42 = C4L.power(2)
say('  C4^2 fixes how many roots; which kinds of the ten places it fixes (all neutral doublet roots fixed by C4^2):', [pname(p) for p in PAIRS if C42.img[L0[p]][1] == L0[p]], ';  C4^2 as a permutation of the five chi:', {k: (places(C42.img[CHI[k]][1])[0] if TL[C42.img[CHI[k]][1]].kind == 'e^c' else TL[C42.img[CHI[k]][1]].kind) for k in PN})

# ------------------------------------------------------------------ 5. the two classes compared
say('\n=== 5. The two classes: joining root on {1,X} (class {1X,4X}) against {2,X} (class {2X,3X}); kept sectors Q:i, u^c:-i (and the other three sign choices give the same spectra by 3d / run 1979) ===')
spUp, spDn, spLe = {}, {}, {}
P1, P2 = ('1', '4'), ('2', '3')
kQ, kU = kset2('i', 'i'), kset2('-i', '-i')
Qk, Uk = keep(secs['QU'], kQ), keep(secs['UC'], kU)
QDk, DCk = keep(secs['QD'], kQ), keep(secs['DC'], kU)
ECk, LMk = keep(secs['EC'], kQ), keep(secs['LM'], kU)
UpA, DnA, LeA = proj(UALL, QU, UC, Qk, Uk), proj(DALL, QD, DC, QDk, DCk), proj(EALL, EC, LM, ECk, LMk)
NEUL = sorted(L0.values(), key=lambda r: [IDX[p] for p in places(r)]); MOVL = sorted(MOV.values(), key=lambda r: [IDX[p] for p in places(r)])
sNL = sector_basis(two, NEUL); sMV = sector_basis(two, MOVL)
Lk = keep(sNL, kset2('-i', '-i')); Nk = keep(sMV, kset2('i', 'i'))
for J in (('1', 'X'), ('2', 'X')):
    phi = {P1: a_, P2: b_}; phi[J] = v_
    U_, D_, E_ = cl(subsK(UpA, phi)), cl(subsK(DnA, phi)), cl(subsK(LeA, phi))
    say(f'  J = {"".join(J)}: ranks (up, down, lepton) {(crank(U_), crank(D_), crank(E_))}')
    say(f'      up mass^2: {spec(U_)}')
    say(f'      down: {spec(D_)}      lepton == down: {spec(D_) == spec(E_)}')
    Fm = form(MOVL, NEUL, {LB0[p]: phi.get(p, 0) for p in PAIRS}, eps)
    Mk = proj(Fm, MOVL, NEUL, Nk, Lk).applyfunc(lambda t: sp.factor(sp.simplify(t)))
    zero_cols = [gname(Lk[j][1]) for j in range(Mk.cols) if all(sp.simplify(x) == 0 for x in Mk.col(j))]
    say(f'      neutral: table {Mk.rows} x {Mk.cols}, rank {crank(Mk)}; kept neutral members {[gname(v) for _, v in Lk]}; with no term at all: {zero_cols}; without a mass: {Mk.cols - crank(Mk)}')
    # all four sign choices of 3d that give rank 3, the same spectra?
sp_by_choice = {}
for (s1, s2, t1, t2) in [('i', 'i', '-i', '-i'), ('i', '-i', '-i', 'i'), ('-i', 'i', 'i', '-i'), ('-i', '-i', 'i', 'i')]:
    Qk_, Uk_ = keep(secs['QU'], kset2(s1, s2)), keep(secs['UC'], kset2(t1, t2))
    UpA_ = proj(UALL, QU, UC, Qk_, Uk_)
    out_ = []
    for J in (('1', 'X'), ('2', 'X')):
        phi = {P1: a_, P2: b_}; phi[J] = v_
        out_.append(spec(cl(subsK(UpA_, phi))))
    sp_by_choice[(s1, s2, t1, t2)] = out_
say('  the four opposite-sector choices (s14, s23, t14, t23) give the same up-type mass^2 polynomials at J = 1X and 2X:', len(set(tuple(map(str, v)) for v in sp_by_choice.values())) == 1)
say(f'  [{time.time() - T0:.0f} s]')
open(os.path.join(HERE, 'out.txt'), 'w').write('\n'.join(LOG) + '\n')
