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

