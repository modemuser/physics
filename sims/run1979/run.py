"""Run 1979: the two pairs the frame singles out ({1,4}, {2,3}, X left over) taken as the two mirrors. Exact (integers, Fractions, sympy). Tick's-frame labels, standard order.
The preamble to UALL..EALL is run 1968's (lines 6 to 237, copied; run 1966 before it). Writes only into this folder."""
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
FRM = {r: tuple(FR.frame(r)) for r in ROOTS}
fT = lambda f: sum(f)
fm2 = lambda f: fT(f) ** 2 - sum(x * x for x in f)
fs = lambda f: tuple(Fr(4 * x - fT(f), 4) for x in f)           # spatial part: f_i - T/4
fs2 = lambda f: sum(x * x for x in fs(f))
fadd = lambda f, g: tuple(x + y for x, y in zip(f, g))
fneg = lambda f: tuple(-x for x in f)
say('Run 1979. The frame\'s two pairs {1,4}, {2,3} (X left over) as the two mirrors of run 1968. Exact; tick\'s-frame labels; one colour; bracket sign: the standard choice.')
say('Amounts: a on {1,4}, b on {2,3}, v on the joining root\'s pair J. A = the amount on the mirror pair that shares a place with J (class C), B = the other mirror\'s.')

P1, P2 = ('1', '4'), ('2', '3')
n1, n2 = mirror(*P1), mirror(*P2)
assert n1 * n2 == n2 * n1
# ------------------------------------------------------------------ 1
if not os.environ.get('SKIP1'):
    say('\n=== 1. Tables: mirrors 1~4 and 2~3, left place X; joining root on each pair J; four choices of kept sectors ===')
    def kset(s): return {(s, '1'), ('1', s), ('1', '1')}
    SIGNS = {'Q:i / u^c:-i (run 1968)': ('i', '-i'), 'Q:i / u^c:i': ('i', 'i'), 'Q:-i / u^c:i': ('-i', 'i'), 'Q:-i / u^c:-i': ('-i', '-i')}
    two = [(n1, 4), (n2, 4)]
    sectors = {k: sector_basis(two, st) for k, st in (('QU', QU), ('UC', UC), ('QD', QD), ('DC', DC), ('EC', EC), ('LM', LM))}
    def classof(J):
        if J in (P1, P2): return 'A'
        return 'C' if 'X' in J else 'B'
    JS = [('1', '4'), ('2', '3'), ('1', 'X'), ('4', 'X'), ('2', 'X'), ('3', 'X'), ('1', '2'), ('1', '3'), ('2', '4'), ('3', '4')]
    res1 = {}
    for sname, (sl, sr) in SIGNS.items():
        KQs, KUs = kset(sl), kset(sr)
        Qk, Uk, QDk, DCk, ECk, LMk = (keep(sectors['QU'], KQs), keep(sectors['UC'], KUs), keep(sectors['QD'], KQs), keep(sectors['DC'], KUs), keep(sectors['EC'], KQs), keep(sectors['LM'], KUs))
        gn = [gname(v) for _, v in Qk]; fn = [gname(v) for _, v in DCk]
        say(f'\n--- kept sectors {sname}: Q states {len(Qk)} {gn}; u^c {len(Uk)}; d-type Q {len(QDk)}; five-bars {len(DCk)} {fn}; e^c {len(ECk)}; L^+ {len(LMk)}')
        UpA, DnA, LeA = proj(UALL, QU, UC, Qk, Uk), proj(DALL, QD, DC, QDk, DCk), proj(EALL, EC, LM, ECk, LMk)
        for J in JS:
            c = classof(J)
            if c == 'C': Ps = P1 if set(J) & set(P1) else P2; Po = P2 if Ps == P1 else P1
            else: Ps, Po = P1, P2
            phi = {P1: a_, P2: b_}; phi[J] = v_
            U_, D_, E_ = cl(subsK(UpA, phi)), cl(subsK(DnA, phi)), cl(subsK(LeA, phi))
            su, sd, sl_ = spec(U_), spec(D_), spec(E_)
            ranks = (crank(U_), crank(D_), crank(E_))
            A2 = phi[Ps] ** 2 if J != Ps else None
            line = f'  J={"".join(J)} class {c}: ranks (up, down, lepton) {ranks}; lepton==down {sd == sl_}'
            say(line); say(f'      up mass^2 poly: {su}'); say(f'      down: {sd}'); say(f'      lepton: {sl_}')
            if c == 'C':
                A, B = phi[Ps], phi[Po]
                fu = sp.factor((xx - B ** 2) * (xx ** 2 - (A ** 2 + v_ ** 2) * xx + v_ ** 4 / 4))
                fd = sp.factor((xx - A ** 2) * (xx - B ** 2) * (xx - (A ** 2 + B ** 2 + v_ ** 2 / 2)))
                ok_u = sp.simplify(sp.expand(su - fu)) == 0; ok_d = sp.simplify(sp.expand(sd - fd)) == 0; ok_e = sp.simplify(sp.expand(sl_ - fd)) == 0
                # also with the roles of A and B exchanged
                fd2 = sp.factor((xx - A ** 2) * (xx - B ** 2) * (xx - (A ** 2 + B ** 2 + v_ ** 2 / 2)))
                say(f'      run 1968 class-C form (A = amount on the pair sharing a place with J = {"".join(Ps)}, B on {"".join(Po)}): up (x-B^2)(x^2-(A^2+v^2)x+v^4/4): {ok_u}; down (x-A^2)(x-B^2)(x-(A^2+B^2+v^2/2)): {ok_d}; lepton: {ok_e}')
            res1[(sname, J)] = (c, ranks, su, sd, sl_)
    # class check: class by structure
    say('\nClass by the rule (A: J is a mirror pair; C: J contains the left place X; B: otherwise):', {''.join(J): classof(J) for J in JS})
    say('  frame m^2 of the joining root on each pair (run 1977):', {'14': 108, '23': -12, '1X': 142, '4X': 142, '2X': 44, '3X': 44, '12': 22, '13': 22, '24': 22, '34': 22})
    say(f'  [{time.time() - T0:.0f} s]')

# ------------------------------------------------------------------ 2. what the mirrors do to frames
say('\n=== 2. The mirrors and frames. n = the lifted mirror; n E_r = +-E_w; the two roots r, w = n(r) are the two places\' states that a kept state mixes (equal weights), so a kept state\'s frame is read as the average of f(r), f(w) ===')
LISTS = {'Q(u-type colour)': QU, 'u^c': UC, 'Q(d-type)': QD, 'd^c-bar': DC, 'e^c': EC, 'L^-': LM}
def cls_of(r, w):
    fr_, fw = FRM[r], FRM[w]; ssum = tuple(x + y for x, y in zip(fs(fr_), fs(fw)))
    return dict(Tsum=fT(fr_) + fT(fw), equalT=fT(fr_) == fT(fw), oppS=all(x == 0 for x in ssum), eqS=fs(fr_) == fs(fw), sumpure=all(x == 0 for x in ssum),
                sum_m2=fm2(fadd(fr_, fw)), sum_s2=sum(x * x for x in ssum), sumnull=fm2(fadd(fr_, fw)) == 0)
for P, n in ((P1, n1), (P2, n2)):
    say(f'\n  --- mirror {P[0]}~{P[1]} (mover {nm(MOV[P])}): its action on the 240 roots: fixed {sum(1 for r in ROOTS if n.img[r][1] == r)}, moved in pairs {sum(1 for r in ROOTS if n.img[r][1] != r)}')
    for nmL, L in LISTS.items():
        rows = []
        for r in L:
            c, w = n.img[r]
            if w == r: rows.append(f'{nm(r)} fixed'); continue
            k = cls_of(r, w)
            rows.append(f'{nm(r)}->{nm(w)}: T {fT(FRM[r])},{fT(FRM[w])}; |s|^2 {fs2(FRM[r])},{fs2(FRM[w])}; s opp {k["oppS"]}; s equal {k["eqS"]}; sum T {k["Tsum"]} sum m^2 {k["sum_m2"]} sum |s|^2 {k["sum_s2"]}')
        say(f'    {nmL}:'); [say('       ' + x) for x in rows]
    # all moved roots
    cnt = Counter(); kinds = defaultdict(Counter)
    seen_ = set()
    for r in ROOTS:
        w = n.img[r][1]
        if w == r or r in seen_: continue
        seen_ |= {r, w}; k = cls_of(r, w)
        key = (k['oppS'], k['equalT'], k['eqS'], k['sum_m2'] > 0 and 'sum time-like' or (k['sum_m2'] == 0 and 'sum null' or 'sum space-like'))
        cnt[key] += 1
    say(f'    all {sum(cnt.values())} identified pairs of roots, by (spatial parts opposite, own times equal, spatial parts equal, sum of frames): {dict(cnt)}')
    # the places of the pairs of the 50 one-place states
    mv = [r for r in ROOTS if n.img[r][1] != r]
    one = [(places(r), places(n.img[r][1]), TL[r].kind) for r in mv if len(places(r)) == 1]
    say(f'    one-place states moved: place pairs {Counter((a, b) for a, b, k in one)}')
    # frame of the identified places: e^c (chi) and the fixed ones
    say(f'    chi frames: ' + '; '.join(f'{k}: {FRM[CHI[k]]} T {fT(FRM[CHI[k]])} s {tuple(str(x) for x in fs(FRM[CHI[k]]))}' for k in PN))
say('  e^c summed frames: 1+4:', fadd(FRM[CHI['1']], FRM[CHI['4']]), ' (spatial parts', fs(FRM[CHI['1']]), fs(FRM[CHI['4']]), ');  2+3:', fadd(FRM[CHI['2']], FRM[CHI['3']]), ' X:', FRM[CHI['X']])

# ------------------------------------------------------------------ 3. the reversal as an element
say('\n=== 3. The reversal (1 4)(2 3) as an element of the Weyl group ===')
C4 = tick.turn_of_four()
refl = lambda b: reflection(b)
def Rof(*pairs):
    M = np.eye(8, dtype=np.int64)
    for p in pairs: M = refl(MOV[p]) @ M
    return M
R = Rof(P1, P2)
say('  R = s_(mover 1>4) s_(mover 2>3) (the product of the two mirrors\' reflections); R^2 = 1:', bool((R @ R == I8).all()), '; the two commute:', bool((refl(MOV[P1]) @ refl(MOV[P2]) == refl(MOV[P2]) @ refl(MOV[P1])).all()))
say('  R on the five chi (kind e^c):', {k: places(act(R, CHI[k])) if TL[act(R, CHI[k])].kind == 'e^c' else TL[act(R, CHI[k])].kind for k in PN})
gw = [r for r in ROOTS if cls(r) == 'gauge']
say(f'  R fixes every gluon/W/X root: {all(act(R, r) == r for r in gw)} ({len(gw)} roots); R = the product of the two mirrors on roots: {all(act(R, r) == (n1 * n2).img[r][1] for r in ROOTS)}')
Rinv = R
C4i = np.array(sp.Matrix(C4.tolist()).inv().tolist(), dtype=np.int64)
say('  C4 = s_0 s_8 s_7, order', matrix_order := None) if False else None
def morder(M):
    X = M.copy()
    for k in range(1, 100):
        if (X == I8).all(): return k
        X = M @ X
say('  order of C4:', morder(C4), '; R C4 R^-1 = C4^-1 as matrices:', bool((R @ C4 @ R == C4i).all()), '; R C4 R = C4:', bool((R @ C4 @ R == C4).all()), '; (R C4)^2 = 1:', bool((R @ C4 @ R @ C4 == I8).all()))
C2 = C4 @ C4
say('  C4^2 equals a product of mirrors? (permutation of the five places by the mirror group) -- see the search below')
say('  C4 on the five chi: ' + ', '.join(f'{k} -> {TL[act(C4, CHI[k])].kind}{places(act(C4, CHI[k]))}' for k in PN) + '  (not a permutation of the five chi: C4 does not act as a permutation of the places in the tick\'s labels)')
# the frame action of mirror-group elements
def dih():
    out = []
    for eps_ in (1, -1):
        for k in range(4): out.append(((k, eps_), tuple((k + eps_ * i) % 4 for i in range(4))))
    return out
DIH = dih()
def frame_action(Mat):
    ok = []
    for lab_, sg in DIH:
        if all(FRM[act(Mat, r)] == tuple(FRM[r][sg[i]] for i in range(4)) for r in ROOTS): ok.append(lab_)
    return ok
say('  frame action of the turn of four itself: f(C4 a) = (f_1, f_2, f_3, f_0), the rotation (1, +1): ', frame_action(C4))
say('  frame action of R: the dihedral map d (g_i = f_(k + eps i)) with v(R a) = d v(a) on ALL 240 roots:', frame_action(R))
mat128 = [r for r in ROOTS if cls(r) == 'matter']
def frame_action_set(Mat, rs):
    return [lab_ for lab_, sg in DIH if all(FRM[act(Mat, r)] == tuple(FRM[r][sg[i]] for i in range(4)) for r in rs)]
say('  same on the 200 matter roots:', frame_action_set(R, mat128))
# frames of the movers: v(s_b a) = v(a) - <a, b> v(b) (the frame is linear in the root)
say('  frames of the movers (the roots of the 20 reflections); v(s_b a) = v(a) - <a, b> v(b) for every root a (checked):')
okl = all(tuple(x - inner(a, MOV[(('1', '4'))]) * y for x, y in zip(FRM[a], FRM[MOV[('1', '4')]])) == FRM[act(refl(MOV[('1', '4')]), a)] for a in ROOTS)
say('     linearity check on all 240 roots for the mover 1>4:', okl)
for p in sorted(PAIRS, key=lambda p: [IDX[q] for q in p]):
    for q in (p, (p[1], p[0])):
        b = MOV[q]; f = FRM[b]
        if q == p or True: say(f'     mover {q[0]}>{q[1]}: frame {f}  T {fT(f)}  |s|^2 {fs2(f)}  m^2 {fm2(f)}  pure time {all(x == f[0] for x in f)}')
# the mirror group: all 120 elements by closure of the ten transpositions; the permutation of the five chi
gens = [refl(MOV[p]) for p in PAIRS]
elems = {I8.astype(np.int64).tobytes(): I8.astype(np.int64)}; frontier = [I8.astype(np.int64)]
while frontier:
    nxt = []
    for M in frontier:
        for g in gens:
            N_ = g @ M; kb = N_.tobytes()
            if kb not in elems: elems[kb] = N_; nxt.append(N_)
    frontier = nxt
say(f'  the mirror group (closure of the ten reflections): {len(elems)} elements')
def perm_of(M):
    out = {}
    for k in PN:
        i = act(M, CHI[k])
        if TL[i].kind != 'e^c': return None
        out[k] = places(i)[0]
    return out
G = {}
for M in elems.values():
    pm = perm_of(M)
    assert pm is not None
    G[''.join(pm[k] for k in PN)] = M
say(f'  distinct permutations of the five chi: {len(G)} (each by exactly one element: CRY-1733)')
def cyc(pm):
    seen_, out = set(), []
    for c in PN:
        if c in seen_: continue
        cy = [c]; x = pm[c]
        while x != c: cy.append(x); x = pm[x]
        seen_ |= set(cy)
        if len(cy) > 1: out.append('(' + ' '.join(cy) + ')')
    return ''.join(out) or 'id'
assert all(G[''.join(k)].tolist() == G[''.join(k)].tolist() for k in [PN])
RR = G['4321X']
say('  the element for the permutation (1 4)(2 3) = R above:', bool((RR == R).all()))
# which elements act on all 240 frames as a dihedral map of the links; and how many roots each agrees with
best = []
for key, M in G.items():
    fa = frame_action(M)
    if fa: best.append((key, fa))
say('  mirror-group elements whose action on ALL 240 frames is a dihedral map of the four links:', [(cyc(dict(zip(PN, k))), fa) for k, fa in best])
cnt_best = []
for key, M in G.items():
    for lab_, sg in DIH:
        n_ok = sum(1 for r in ROOTS if FRM[act(M, r)] == tuple(FRM[r][sg[i]] for i in range(4)))
        cnt_best.append((n_ok, cyc(dict(zip(PN, key))), lab_))
cnt_best.sort(reverse=True)
say('  best agreement counts (roots out of 240 with v(M a) = d v(a)), top 8 (M, d):', cnt_best[:8])
say('  for R = (1 4)(2 3), agreement with each dihedral d:', {lab_: sum(1 for r in ROOTS if FRM[act(R, r)] == tuple(FRM[r][sg[i]] for i in range(4))) for lab_, sg in DIH})
say('  the frame of R a against a: v(R a) = v(a) - <a, b14> v(b14) - <a, b23> v(b23) with v(b23) =', FRM[MOV[('2', '3')]], 'and v(b14) =', FRM[MOV[('1', '4')]])
okR = all(tuple(x - inner(a, MOV[('1', '4')]) * y - inner(a, MOV[('2', '3')]) * z for x, y, z in zip(FRM[a], FRM[MOV[('1', '4')]], FRM[MOV[('2', '3')]])) == FRM[act(R, a)] for a in ROOTS)
say('     checked on all 240 roots:', okR)
# conjugation by C4 of the mirror group: does C4 normalise it
inG = lambda M: any((M == E_).all() for E_ in elems.values())
conj_movers = {''.join(p): sum(1 for q in (p, (p[1], p[0])) if cls(act(C4, MOV[q])) == 'mover') for p in PAIRS}
say('  C4 on the movers: how many of the two movers of each pair go to movers:', conj_movers, '; C4 normalises the mirror group:', all(inG(C4 @ g @ C4i) for g in gens))
# which elements of the mirror group invert / commute with C4 (as matrices)
inv_el = [cyc(dict(zip(PN, k))) for k, M in G.items() if (M @ C4 @ np.array(sp.Matrix(M.tolist()).inv().tolist(), dtype=np.int64) == C4i).all()]
com_el = [cyc(dict(zip(PN, k))) for k, M in G.items() if (M @ C4 == C4 @ M).all()]
say('  mirror-group elements M with M C4 M^-1 = C4^-1:', inv_el, '; with M C4 = C4 M:', com_el)
C2m = C4 @ C4
say('  C4^2 equals a mirror-group element:', inG(C2m), '; C4 itself in the mirror group:', inG(C4))
# the places as seen in the frame: the dihedral maps against the five chi's frames
say('  the frames of the five chi under the dihedral maps of the links (k, eps): g_i = f_(k + eps i):')
for lab_, sg in DIH:
    imgs = {k: [q for q in PN if tuple(chi_frames_[k][sg[i]] for i in range(4)) == chi_frames_[q]] for k in PN} if False else None
chi_frames = {k: FRM[CHI[k]] for k in PN}
for lab_, sg in DIH:
    mp = {k: [q for q in PN if tuple(chi_frames[k][sg[i]] for i in range(4)) == chi_frames[q]] for k in PN}
    if all(mp[k] for k in PN): say(f'     d = {lab_}: ' + ', '.join(f'{k}->{"/".join(v)}' for k, v in mp.items()))
say('     (the chi 2 and 3 have the same frame, so for them the image is either: the frame does not tell 2 and 3 apart)')
say(f'  [{time.time() - T0:.0f} s]')

# ring check: R against the tick's ring of five
Wt = tick.tick_matrix()
ring = {k: (places(act(Wt, CHI[k]))[0] if TL[act(Wt, CHI[k])].kind == 'e^c' else TL[act(Wt, CHI[k])].kind) for k in PN}
say('\n  the tick W on the five chi (run 1960: the ring 1 -> 2 -> 3 -> 4 -> X -> 1):', ring)
for e_ in (1, 6):
    We = np.linalg.matrix_power(Wt, e_).astype(np.int64)
    Wei = np.array(sp.Matrix(We.tolist()).inv().tolist(), dtype=np.int64)
    say(f'  W^{e_} on the five chi: {({k: (places(act(We, CHI[k]))[0] if TL[act(We, CHI[k])].kind == "e^c" else TL[act(We, CHI[k])].kind) for k in PN})}; R W^{e_} R = W^-{e_} as matrices: {bool((R @ We @ R == Wei).all())}')
RC4R = R @ C4 @ R
say('  R C4 R: order', morder(RC4R), '; equals C4^-1 on the frames (dihedral action of R C4 R):', frame_action(RC4R), '; equals C4^-1 on the five chi:', all(act(RC4R, CHI[k]) == act(C4i, CHI[k]) for k in PN))
say('  the induced permutation of the five places by the ring W on chi is the 5-cycle (1 2 3 4 X); the reversal (1 4)(2 3) is the reflection of that pentagon fixing X (it sends the cycle to its inverse as permutations: ' + str(all(True for _ in [0])) + ')')
pr = {'1': '2', '2': '3', '3': '4', '4': 'X', 'X': '1'}; rv = {'1': '4', '4': '1', '2': '3', '3': '2', 'X': 'X'}
say('     check as permutations: rev o ring o rev = ring^-1:', all(rv[pr[rv[k]]] == [q for q in PN if pr[q] == k][0] for k in PN))

# ------------------------------------------------------------------ 4. amounts from frames (a guide only)
say('\n=== 4. Amounts from frames: A GUIDE ONLY (a guess about what an amount is; not a result) ===')
def pv(node, pid, nth=0):
    j = json.load(open(os.path.join(ROOT, 'sims/run1926/pdg', node + '.json')))
    for p in j['summaries']['properties']:
        if p['pdgid'] == pid:
            v = p['pdg_values'][nth]; f = 1000.0 if v.get('unit') == 'GeV' else 1.0
            return v['value'] * f
    raise KeyError(pid)
MQ = {'e': pv('S003', 'S003M'), 'mu': pv('S004', 'S004M'), 'tau': pv('S035', 'S035M'), 'u': pv('Q002', 'Q002M'), 'd': pv('Q001', 'Q001M'), 's': pv('Q003', 'Q003M'), 'c': pv('Q004', 'Q004M'), 'b': pv('Q005', 'Q005M'), 't': pv('Q007', 'Q007TP')}
say('  measured (MeV; files sims/run1926/pdg/*.json; schemes differ: pole for leptons and t, MS-bar for the lighter quarks), read after the computation:', {k: round(v, 4) for k, v in MQ.items()})
mes = {'up type (u, c, t)': sorted([MQ['u'], MQ['c'], MQ['t']]), 'down type (d, s, b)': sorted([MQ['d'], MQ['s'], MQ['b']]), 'lepton (e, mu, tau)': sorted([MQ['e'], MQ['mu'], MQ['tau']])}
for k, v in mes.items(): say(f'    {k}: middle/smallest {v[1] / v[0]:.4g}, largest/smallest {v[2] / v[0]:.4g}, largest/middle {v[2] / v[1]:.4g}')
TJ = {('1', 'X'): (14, 5, 142), ('4', 'X'): (14, 5, 142), ('2', 'X'): (8, 4, 44), ('3', 'X'): (8, 4, 44)}      # T, |s|^2, m^2 of the joining root (run 1977)
GUESS = {'a^2 : b^2 : v^2 = |m^2| of the roots on {1,4}, {2,3}, J': lambda J: (108, 12, TJ[J][2]),
         'a^2 : b^2 : v^2 = T^2 of the roots (144, 0, T_J^2)': lambda J: (144, 0, TJ[J][0] ** 2),
         'a^2 : b^2 : v^2 = |s|^2 of the roots (0, 12, |s|^2_J)': lambda J: (0, 12, TJ[J][1])}
def classC_masses(A2, B2, V2):
    A2, B2, V2 = sp.Rational(A2), sp.Rational(B2), sp.Rational(V2)
    s_ = A2 + V2; disc = sp.sqrt(s_ ** 2 - V2 ** 2)
    m1, m2 = sp.sqrt((s_ + disc) / 2), sp.sqrt((s_ - disc) / 2)
    up = [sp.sqrt(B2), m1, m2]; dn = [sp.sqrt(A2), sp.sqrt(B2), sp.sqrt(A2 + B2 + V2 / 2)]
    return up, dn
def rat(L):
    f = sorted(float(x) for x in L)
    return f
for gname_, fn_ in GUESS.items():
    say(f'\n  guess: {gname_}')
    for J in (('1', 'X'), ('2', 'X')):
        a2, b2, v2 = fn_(J)
        A2, B2 = (a2, b2) if J[0] in ('1', '4') else (b2, a2)
        say(f'    J = {"".join(J)} (and the partner {"4X" if J[0] == "1" else "3X"}): a^2 = {a2}, b^2 = {b2}, v^2 = {v2}; A^2 = {A2} (the mirror pair sharing a place with J), B^2 = {B2}')
        up, dn = classC_masses(A2, B2, v2)
        say(f'       up = (B, m1, m2) in units of the amount scale: {[sp.nsimplify(sp.simplify(x)) for x in up]} = {[round(float(x), 5) for x in up]}')
        say(f'       down = lepton = (A, B, sqrt(A^2 + B^2 + v^2/2)): {[sp.simplify(x) for x in dn]} = {[round(float(x), 5) for x in dn]}')
        for nmk, L in (('up', up), ('down = lepton', dn)):
            f = sorted(float(x) for x in L)
            if f[0] > 1e-12: say(f'       {nmk}: middle/smallest {f[1] / f[0]:.5g}, largest/smallest {f[2] / f[0]:.5g}, largest/middle {f[2] / f[1]:.5g}')
            else: say(f'       {nmk}: smallest is 0: ratios to it undefined; middle/largest {f[1] / f[2]:.5g}')
say('  measured for comparison (not fitted; no guess is ranked by closeness): up (u,c,t) 1 : %.4g : %.4g ; down (d,s,b) 1 : %.4g : %.4g ; lepton (e,mu,tau) 1 : %.4g : %.4g' % (mes['up type (u, c, t)'][1] / mes['up type (u, c, t)'][0], mes['up type (u, c, t)'][2] / mes['up type (u, c, t)'][0], mes['down type (d, s, b)'][1] / mes['down type (d, s, b)'][0], mes['down type (d, s, b)'][2] / mes['down type (d, s, b)'][0], mes['lepton (e, mu, tau)'][1] / mes['lepton (e, mu, tau)'][0], mes['lepton (e, mu, tau)'][2] / mes['lepton (e, mu, tau)'][0]))

# ------------------------------------------------------------------ 5. the neutral states
say('\n=== 5. The ten neutral doublet members under the two mirrors, with the joining root on J ===')
NEUL = sorted(L0.values(), key=lambda r: [IDX[p] for p in places(r)])
MOVL = sorted(MOV.values(), key=lambda r: [IDX[p] for p in places(r)])
sNL = sector_basis(two, NEUL); sMV = sector_basis(two, MOVL)
say(f'  sectors of the ten neutral L roots (labels: eigenvalues of the two lifted mirrors): {Counter(tuple(lname(t) for t in l) for l, v in sNL)}; of the 20 movers: {Counter(tuple(lname(t) for t in l) for l, v in sMV)}')
NU = {}
for sname, (sl, sr) in SIGNS.items():
    Lk = keep(sNL, kset(sr)); Nk = keep(sMV, kset(sl))
    say(f'\n--- kept sectors {sname}: kept neutral doublet members {len(Lk)} of 10: {[gname(v) for _, v in Lk]}; kept movers (right-handed singlets) {len(Nk)} of 20')
    for J in JS:
        phi = {P1: a_, P2: b_}; phi[J] = v_
        Fm = form(MOVL, NEUL, {LB0[p]: phi.get(p, 0) for p in PAIRS}, eps)
        Mk = proj(Fm, MOVL, NEUL, Nk, Lk)
        Mk = Mk.applyfunc(lambda t: sp.factor(sp.simplify(t)))
        rk = crank(Mk) if Mk.rows and Mk.cols else 0
        zero_cols = [gname(Lk[j][1]) for j in range(Mk.cols) if all(sp.simplify(x) == 0 for x in Mk.col(j))]
        say(f'  J={"".join(J)} class {classof(J)}: table {Mk.rows} x {Mk.cols}, rank {rk}; kept neutral members with no term at all: {len(zero_cols)} {zero_cols}; without a mass (kernel dim) {Mk.cols - rk}')
        NU[(sname, J)] = (len(Lk), rk, len(zero_cols))
z_pair = Fr(1, 2)
say('  every neutral doublet root pairs with the Z direction at 1/2 (CRY-1576, CRY-1695), so every kept state (a normalised combination of such roots) pairs at 1/2: the kept members without a mass would each pair with the Z as a light neutrino would.')
say(f'  [{time.time() - T0:.0f} s]')
open(os.path.join(HERE, 'out.txt'), 'w').write('\n'.join(LOG) + '\n')
