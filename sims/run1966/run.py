"""Run 1966: identifying places by a turn (a mirror of two places, the turn of three, the tick's ring of five):
does it give the up type a term of a generation with itself, and does it split the degenerate pairs?
Exact (integers, Fractions, sympy). Tick's-frame labels, the standard order. Two hands (CRY-1186).
Preamble and the sign cocycle are run 1963's (run 1959's). A turn is lifted to the algebra by Tits' lift
n_beta = exp(e) exp(-f) exp(e) of each reflection, built with the same cocycle. Writes only into this folder."""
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

# =====================================================================================================
# run 1966's own part
# =====================================================================================================
PRIMES = [p for p in range(101, 2000) if all(p % q for q in range(2, 45))]
from physics.e8 import S as REFL, THETA, I8
PAIRS_M1 = [(a, b) for a in ROOTS for b in ROOTS if inner(a, b) == -1]          # a + b is a root
NEU = sector_rows(Fr(0), C0)
assert len(NEU) == 40 and len(PAIRS_M1) == 240 * 56
gNi = ginv(gN)
Wm = tick.tick_matrix()
PT = gNi @ tick.turn_of_three() @ gN                                              # the turn of three on tick's-frame roots (run 1959)
a_, b_, c_, d_, e_ = sp.symbols('a b c d e', real=True)
c1_, c2_, c3_ = sp.symbols('c1 c2 c3', real=True)
xx = sp.Symbol('x'); zz = sp.Symbol('z')
PHI5 = zz ** 4 + zz ** 3 + zz ** 2 + zz + 1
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

def RUN(eps, tag, out):
    """Everything, for one choice of the bracket's sign. out(*a) prints (or not); returns a dict of the facts to compare between choices."""
    FACT = {}
    for a, b in PAIRS_M1[::37]: assert -eps(a, b) * sgm(eps, add(a, b)) == sgm(eps, a) * sgm(eps, b) * eps(neg(a), neg(b))   # the conjugation is an automorphism
    QU = sorted([r for r in ROOTS if TL[r].kind == 'Q' and TL[r].charge == Fr(2, 3) and ckey(r) == C1], key=lambda r: IDX[places(r)[0]])
    UC = sorted([neg(r) for r in ROOTS if TL[r].kind == 'ubar(u)' and ckey(r) == C1], key=lambda r: IDX[places(r)[0]])
    QD = sorted([r for r in ROOTS if TL[r].kind == 'Q' and TL[r].charge == Fr(-1, 3) and ckey(r) == C1], key=lambda r: IDX[places(r)[0]])
    DC = sorted([neg(r) for r in ROOTS if TL[r].kind == 'dbar' and TL[r].charge == Fr(-1, 3) and ckey(r) == C1], key=lambda r: [IDX[p] for p in places(r)])
    EC = [CHI[k] for k in PN]
    LM = sorted([neg(r) for r in ROOTS if TL[r].kind == 'Lbar' and TL[r].charge == Fr(1)], key=lambda r: [IDX[p] for p in places(r)])
    LBL = [LB0[p] for p in PAIRS]; L0L = [L0[p] for p in PAIRS]; MVL = sorted(MOV.values(), key=lambda r: [IDX[p] for p in places(r)])
    assert len(QU) == len(UC) == len(QD) == 5 and len(DC) == len(LM) == 10
    NEUC = [neg(r) for r in NEU]
    def tables(phiB):
        """up, down, lepton forms for the field phiB on the opposites (and its conjugate on the ten)."""
        ph0 = conj_field(phiB, eps)
        return form(QU, UC, phiB, eps), form(QD, DC, ph0, eps), form(EC, LM, ph0, eps)
    def mirror(i, j): return tits(MOV[(i, j)], eps)

    # ---------------------------------------------------------------- 0
    out(f'=== 0. Set-up ({tag}) ===')
    n12 = mirror('1', '2')
    out('  Tits lift of the reflection in the mover 1>2 is an automorphism of the bracket (all 13440 brackets, and the Killing form):', is_auto(n12, eps))
    gen = {LB0[p]: sp.Integer(PRIMES[3 * i + 1] * (-1) ** i) for i, p in enumerate(PAIRS)}
    U, D, E = tables(gen)
    Sg = sum(v ** 2 for v in gen.values())
    pu = sp.factor((U * U.T).charpoly(xx).as_expr()); pd = sp.factor((D * D.T).charpoly(xx).as_expr()); pe = sp.factor((E * E.T).charpoly(xx).as_expr())
    Pg = sp.expand((sp.Poly((U * U.T).charpoly(xx).as_expr(), xx).all_coeffs()[2] - Sg ** 2) / 2)
    ok0 = sp.expand((U * U.T).charpoly(xx).as_expr() - xx * (xx ** 2 - Sg * xx + Pg) ** 2) == 0 and sp.expand((D * D.T).charpoly(xx).as_expr() - (xx - Sg) * (xx ** 2 - Sg * xx + Pg) ** 2) == 0 and pd == pe
    out('  run 1963 recovered with the opposite carrying the conjugate amount (generic whole amounts): up x (x^2 - S x + P)^2, down = lepton (x - S)(x^2 - S x + P)^2:', ok0)
    FACT['1963'] = ok0

    # ---------------------------------------------------------------- 1  P1
    out('\n=== 1. P1: a lifted turn used as a change of basis ===')
    def Nmat(L, states):
        ix = {r: i for i, r in enumerate(states)}; N = sp.zeros(len(states), len(states))
        for r in states:
            c, w = L.img[r]; N[ix[w], ix[r]] = c
        return N
    c3 = mirror('2', '3') * mirror('1', '2'); c5 = mirror('1', '2') * mirror('2', '3') * mirror('3', '4') * mirror('4', 'X')
    p1 = []
    for name, L in (('mirror 1,2', n12), ('turn of three from two mirrors', c3), ('ring of five from four mirrors', c5)):
        U2 = Nmat(L, QU).T * U * Nmat(L, UC); D2 = Nmat(L, QD).T * D * Nmat(L, DC); E2 = Nmat(L, EC).T * E * Nmat(L, LM)
        same = sp.factor((U2 * U2.T).charpoly(xx).as_expr()) == pu and sp.factor((D2 * D2.T).charpoly(xx).as_expr()) == pd and sp.factor((E2 * E2.T).charpoly(xx).as_expr()) == pe
        Li = L.inv(); back = {Li.img[r][1]: Li.img[r][0] * v for r, v in gen.items()}
        inv_ok = (U2 == form(QU, UC, back, eps))
        p1.append(same and inv_ok)
        out(f'  {name}: mass^2 polynomials of up, down, lepton unchanged: {same}; the table in the turned basis is the table of the amounts turned back: {inv_ok}')
    FACT['P1'] = all(p1)

    # ---------------------------------------------------------------- 2, 3  P2, P3
    out('\n=== 2. P2: the mirror of two places i, j = the reflection in the mover i>j, lifted ===')
    P2rows, P3rows = [], []
    for (i, j) in PAIRS:
        n = mirror(i, j); others = [k for k in PN if k not in (i, j)]
        o = n.order(); sq = (n * n)
        qi, qj = QU[IDX[i]], QU[IDX[j]]
        on_tens = all(sq.img[S_[IDX[k]]] == (-1, S_[IDX[k]]) for S_ in (QU, UC, QD, EC) for k in (i, j)) and all(n.img[S_[IDX[k]]] == (1, S_[IDX[k]]) for S_ in (QU, UC, QD, EC) for k in others)
        fixH = (n.img[LB0[(i, j)]], n.img[L0[(i, j)]]) == ((1, LB0[(i, j)]), (1, L0[(i, j)]))
        fixed_others = [p for p in PAIRS if n.img[LB0[p]] == (1, LB0[p])]
        sq_minus = sorted(''.join(p) for p in PAIRS if sq.img[LB0[p]] == (-1, LB0[p]))
        sQ, sU = sector_basis([(n, 4)], QU), sector_basis([(n, 4)], UC)
        Ua, _, _ = tables({LB0[(i, j)]: a_})
        Up = proj(Ua, QU, UC, sQ, sU)
        nz = sorted((lname(sQ[p][0][0]), lname(sU[q][0][0]), str(sp.Abs(Up[p, q]))) for p in range(5) for q in range(5) if Up[p, q] != 0)
        P2rows.append((o, on_tens, fixH, len(fixed_others), tuple(sq_minus) == tuple(sorted(''.join(sorted((x, k), key=IDX.get)) for x in (i, j) for k in others)), tuple(nz)))
        if (i, j) in (('1', '2'), ('4', 'X')):
            out(f'  pair {i}{j}: order of the lift on the 240 root vectors: {o}; n^2 = -1 on the tens at {i}, {j} (Q, u^c, e^c; eigenvalues i, -i; no invariant state), n = 1 on the tens at the three others: {on_tens}')
            out(f'     n on Q: {nm(qi)} -> {n.img[qi][0]:+d} {nm(n.img[qi][1])}, {nm(qj)} -> {n.img[qj][0]:+d} {nm(n.img[qj][1])};  the neutral doublet root on {{{i},{j}}} and its opposite are fixed with sign +1: {fixH}')
            out(f'     amounts (opposites) fixed by n: on {[" ".join(p) for p in fixed_others]}; n^2 = -1 (no invariant) on the six that share one place with {{{i},{j}}}: {sq_minus}')
            out(f'     eigenstates of Q: {labs(sQ)}')
            out(f'     the up-type table of the amount a on {{{i},{j}}} in the eigenbasis: nonzero entries (Q sector, u^c sector, size): {nz}')
        # ---- P3
        Qk = keep(sQ, {('i',), ('1',)}); Uk = keep(sU, {('-i',), ('1',)}); Uk_same = keep(sU, {('i',), ('1',)})
        up1 = spec(proj(Ua, QU, UC, Qk, Uk)); up1_same = spec(proj(Ua, QU, UC, Qk, Uk_same))
        _, Da, Ea = tables({LB0[(i, j)]: a_})
        sQD, sDC, sEC, sLM = sector_basis([(n, 4)], QD), sector_basis([(n, 4)], DC), sector_basis([(n, 4)], EC), sector_basis([(n, 4)], LM)
        QDk, DCk = keep(sQD, {('i',), ('1',)}), keep(sDC, {('-i',), ('1',)}); ECk, LMk = keep(sEC, {('i',), ('1',)}), keep(sLM, {('-i',), ('1',)})
        dn1 = spec(proj(Da, QD, DC, QDk, DCk)); le1 = spec(proj(Ea, EC, LM, ECk, LMk))
        # the four amounts the mirror leaves alone
        phi4 = {LB0[(i, j)]: a_}; cs = (c1_, c2_, c3_)
        for t, p in enumerate([p for p in fixed_others if p != (i, j)]): phi4[LB0[p]] = cs[t]
        U4, D4, E4 = tables(phi4)
        up4 = spec(proj(U4, QU, UC, Qk, Uk)); dn4 = spec(proj(D4, QD, DC, QDk, DCk)); le4 = spec(proj(E4, EC, LM, ECk, LMk))
        up4full = spec(U4); dn4full = spec(D4)
        # neutral table
        phiN = {LB0[(i, j)]: sp.Integer(7)}; phiN.update(conj_field(phiN, eps))
        FN = form(NEU, NEUC, phiN, eps); sN = sector_basis([(n, 4)], NEU); sNC = sector_basis([(n, 4)], NEUC)
        lab_count = dict(Counter(lname(l[0]) for l, _ in sN))
        res_n = {}
        for nmK, KR, KC in (('1 only', {('1',)}, {('1',)}), ('1 and i', {('1',), ('i',)}, {('1',), ('-i',)})):
            R_, C_ = keep(sN, KR), keep(sNC, KC); Mn = proj(FN, NEU, NEUC, R_, C_); rk = crank(Mn)
            ker = Mn.nullspace(); Lcols = [q for q, (_, u) in enumerate(C_) if all(TL[x].kind == 'L' for x in u)]
            lightL = sp.Matrix([[kv[q] for kv in ker] for q in Lcols]).rank() if ker and Lcols else 0
            res_n[nmK] = (len(R_), rk, len(C_) - rk, len(Lcols), lightL)
        rk_full = crank(FN)
        P3rows.append((str(up1), str(up1_same), str(dn1), str(le1), str(up4), str(dn4), str(le4), str(up4full), str(dn4full), str(sorted(lab_count.items())), rk_full, str(sorted(res_n.items()))))
        if (i, j) in (('1', '2'), ('4', 'X')):
            out(f'  --- P3, pair {i}{j}: keep one eigen-sector: Q (and e^c): sector i and the three other places; u^c: sector -i and the three others (four generations) ---')
            out(f'     amount a on {{{i},{j}}} alone: up mass^2: {up1} = 0;  (keeping the SAME sector i of u^c instead: {up1_same} = 0)')
            out(f'        down mass^2: {dn1} = 0;  lepton: {le1} = 0   (five-bars kept: sector -i and the fixed ones, {len(DCk)} of ten)')
            out(f'     all four amounts the mirror fixes (a on {{{i},{j}}}; c1, c2, c3 on the pairs of the three others): unprojected up {up4full}; down {dn4full}')
            out(f'        projected: up {up4} = 0; down {dn4} = 0; lepton {le4} = 0')
            out(f'     neutral table (40 x 40; a and its conjugate on {{{i},{j}}}, whole number 7): rank {rk_full}; sectors of n on the 40: {sorted(lab_count.items())}')
            for k_, (nr, rk, nl, nL, lL) in res_n.items(): out(f'        kept sector {k_}: {nr} states, rank {rk}, without mass {nl}; neutral doublet members kept {nL}, of them without mass {lL}')
    out('  all ten pairs: order of the lift', sorted(set(r[0] for r in P2rows)), '; n^2 = -1 on the two tens, 1 on the three others:', all(r[1] for r in P2rows), '; root on {i,j} and its opposite fixed with sign +1:', all(r[2] for r in P2rows),
        '; number of the ten amounts fixed:', sorted(set(r[3] for r in P2rows)), '; n^2 = -1 on the six sharing a place:', all(r[4] for r in P2rows))
    out('  all ten pairs: the amount on {i,j} joins exactly (Q sector, u^c sector, size):', sorted(set(r[5] for r in P2rows)))
    out('  all ten pairs give the same P3 polynomials and neutral counts (so {4,X} does not differ):', len(set(P3rows)) == 1)
    FACT['P2'] = sorted(set(P2rows)); FACT['P3'] = sorted(set(P3rows))

    # ---------------------------------------------------------------- 4  the tick
    out('\n=== 3. The lifted tick and the ring of five ===')
    LW = IDL; nine = []
    for k in tick.STANDARD_ORDER:
        beta = tuple(THETA) if k == 0 else tuple(int(v) for v in I8[k - 1])
        nine.append(tits(beta, eps)); LW = nine[-1] * LW
    okperm = all(LW.img[r][1] == act(Wm, r) for r in ROOTS)
    oW = LW.order(); L30 = LW.power(30)
    out(f'  the nine lifts in the standard order give the tick on the roots: {okperm}; an automorphism: {is_auto(LW, eps)}; order of the lifted tick on the 240 root vectors: {oW} (on the roots: {LW.perm_order()})')
    sgn30 = Counter((TL[r].kind, L30.img[r][0]) for r in ROOTS)
    out('  (lifted tick)^30 is a sign on each root vector; by kind:', {f'{k} {s:+d}': n for (k, s), n in sorted(sgn30.items())})
    ringsW = Counter()
    for orb, cs in LW.orbits(ROOTS): ringsW[(tuple(sorted(Counter(TL[r].kind for r in orb).items())), len(orb), int(np.prod(cs)))] += 1
    out('  rings of the lifted tick (kinds in the ring; length L; product of signs e: eigenvalues are the L-th roots of e):')
    for (kinds, L_, e), n in sorted(ringsW.items(), key=lambda t: (t[0][1], t[0][0])): out(f'     {n} x  L = {L_}, e = {e:+d}: {dict(kinds)}')
    # each of the nine lifts or its inverse (the sign of that root vector): 512 lifted ticks
    nine_i = [n_.inv() for n_ in nine]; cnt512 = Counter()
    for bits in itertools.product((0, 1), repeat=9):
        Lb = IDL
        for t_, bt in enumerate(bits): Lb = (nine_i[t_] if bt else nine[t_]) * Lb
        g_ = Lb.power(6); q_ = QU[0]
        sg = {}
        for nmS, st in (('Q', QU), ('u^c', UC), ('e^c', EC), ('d^c', DC), ('L', L0L), ('mover', MVL)):
            sg[nmS] = sorted(set(int(np.prod(cs)) for o_, cs in g_.orbits(st)))
        cnt512[(Lb.order(), tuple((k_, tuple(v_)) for k_, v_ in sg.items()))] += 1
    out('  each of the nine lifts or its inverse (512 lifted ticks; they differ by turns that leave every root in place): (order on the 240 root vectors; sign product of (lift)^6 on its rings of five, by kind): number of choices:')
    for (o_, sg), n_ in sorted(cnt512.items()): out(f'     order {o_}: {dict(sg)}: {n_}')
    out('     6Y is odd for Q and the doublets, even for u^c, d^c, e^c and the movers: the two classes differ by the half turn about the day vector (hypercharge), exp(i pi 6Y)')
    FACT['512'] = sorted(cnt512.items())
    orbH = [o for o in LW.orbits([LB0[('1', '2')], LB0[('1', '3')]])]
    out('  the tick on the opposite neutral doublet roots: ring through {1,2}:', [nm(r) for r in orbH[0][0]], ' sign product', int(np.prod(orbH[0][1])))
    out('     so an amount invariant under the tick itself sits equally on the neutral and the charged member (not a neutral amount); W^6 keeps charge and colour and moves the places one on:')
    g5 = LW.power(6)
    place_ok = all(places(g5.img[CHI[PN[t]]][1]) == (PN[(t + 1) % 5],) and TL[g5.img[QU[t]][1]].kind == 'Q' and g5.img[QU[t]][1] == QU[(t + 1) % 5] for t in range(5))
    out(f'     W^6: place t -> t+1 on Q (same colour and charge) and e^c: {place_ok}; order of (lifted tick)^6: {g5.order()};  the product of the four mirrors 4>X, 3>4, 2>3, 1>2 (first to last; c5): places', [places(c5.img[CHI[k]][1])[0] for k in PN], 'order', c5.order())
    def ring_info(G, states): return sorted((len(o), int(np.prod(cs))) for o, cs in G.orbits(states))
    SETS = (('Q (one colour, charge 2/3)', QU), ('u^c', UC), ('Q (charge -1/3)', QD), ('e^c', EC), ('d^c (ten pairs)', DC), ('charged doublet member (ten pairs)', LM), ('opposite neutral doublet roots (ten)', LBL), ('neutral doublet roots (ten)', L0L), ('20 movers', MVL))
    for nmG, G in (('(lifted tick)^6', g5), ('c5', c5)):
        out(f'  {nmG}: rings (length, sign product e; eigenvalues = the fifth roots of e, i.e. e z^k, z = exp(2 pi i/5)):')
        for nmS, st in SETS: out(f'     {nmS}: {ring_info(G, st)}')
        if nmG == 'c5': FACT['rings ' + nmG] = [(nmS, ring_info(G, st)) for nmS, st in SETS]
    FACT['tick order'] = (okperm, place_ok, c5.order())
    # c5 against (lifted tick)^6: do they differ by signs only?
    samep = all(g5.img[r][1] == c5.img[r][1] for r in ROOTS)
    diff = Counter((TL[r].kind, g5.img[r][0] * c5.img[r][0]) for r in ROOTS)
    out('  (lifted tick)^6 and c5 are the same turn of the roots:', samep, '; as lifts they are equal:', g5 == c5, '; signs by which they differ, by kind:', {f'{k} {s_:+d}': n_ for (k, s_), n_ in sorted(diff.items())})
    FACT['g5 = c5 on roots'] = samep
    # modes: use c5 (inside the group of the five places); eigenvalue e z^k on a ring with sign product e
    G = c5
    def modes(states):
        res = []
        for orb, cs in G.orbits(states):
            e = int(np.prod(cs)); L_ = len(orb)
            assert L_ == 5
            for k in range(5):
                x, v = sp.Integer(1), {}
                for t in range(5):
                    v[orb[t]] = x; x = sp.rem(sp.expand(x * cs[t] * e * zz ** ((-k) % 5)), PHI5, zz)
                res.append(((e, k, ''.join(places(orb[0]))), v))
        return res
    mQ, mU, mH = modes(QU), modes(UC), modes(LBL)
    out('  modes of c5 (eigenvalue e z^k): Q:', [(e, k) for (e, k, _), _ in mQ], ' u^c:', [(e, k) for (e, k, _), _ in mU], ' amounts:', [(e, k, o) for (e, k, o), _ in mH])
    joins, diag_any = [], False
    for (eh, kh, oh), vh in mH:
        # the field in this mode: H = sum vh[r] E_r (complex); table entries are polynomials in z
        Fh = form(QU, UC, {r: sp.Symbol('H_' + nm(r)) for r in LBL}, eps).subs({sp.Symbol('H_' + nm(r)): vh.get(r, 0) for r in LBL}, simultaneous=True)
        for q_, ((eq, kq, _), vq) in enumerate(mQ):
            for u_, ((eu, ku, _), vu) in enumerate(mU):
                val = sp.rem(sp.expand(sum(vq[QU[s]] * Fh[s, t] * vu[UC[t]] for s in range(5) for t in range(5))), PHI5, zz)
                if val != 0:
                    joins.append((kq, ku, kh, oh, eq * eu * eh)); diag_any |= (kq == ku)
    rule = all((kq + ku + kh) % 5 == 0 and e == 1 for kq, ku, kh, oh, e in joins)
    out(f'  up-type joins in the modes (Q mode k, u^c mode l, amount mode m): {len(joins)} nonzero of {5 * 5 * 10}; all obey k + l + m = 0 mod 5 (product of the three eigenvalues 1): {rule}')
    out(f'     allowed by that rule: {sum(1 for k in range(5) for l in range(5) for (e, m, o), _ in mH if (k + l + m) % 5 == 0)}; a join of Q mode k with u^c mode k (the same label): {diag_any}')
    out('     (the rule would allow k = l through the amount mode -2k; those entries are nought: the table is antisymmetric in any basis the two tens share)')
    FACT['modes'] = (len(joins), rule, diag_any)
    # invariant amounts
    def invariant_field(G, syms, reps, sign=1):
        phi = {}
        for s_, rep in zip(syms, reps):
            orb, cs = [o for o in G.orbits([rep])][0]
            e = int(np.prod(cs))
            if e != sign: return None, e
            x = s_
            for t in range(len(orb)): phi[orb[t]] = x; x = x * cs[t] * sign
        return phi, 1
    out('\n=== 4. P4: amounts invariant under the ring of five ===')
    P4 = {}
    for nmG, G_ in (('c5', c5), ('(lifted tick)^6', g5)):
        phi, e = invariant_field(G_, (a_, b_), (LB0[('1', '2')], LB0[('1', '3')]))
        if phi is None:
            phi, e2 = invariant_field(G_, (a_, b_), (LB0[('1', '2')], LB0[('1', '3')]), sign=-1)
            out(f'  {nmG}: sign product {e} on the rings of the amounts: no nonzero invariant of this lift; with the lift times a common sign on the ten (a phase from the unbroken side) there is:')
        Uv, Dv, Ev = tables(phi)
        out(f'  {nmG}: the invariant amounts (a on the five neighbouring pairs, b on the five others), field components on the opposites:', {nm(r): str(v) for r, v in sorted(phi.items(), key=lambda t: [IDX[p] for p in places(t[0])])})
        pu_, pd_, pe_ = spec(Uv), spec(Dv), spec(Ev)
        out(f'     up mass^2: {pu_} = 0'); out(f'     down mass^2: {pd_} = 0;  lepton the same: {pd_ == pe_}')
        S5, Pm, Pp = 5 * a_ ** 2 + 5 * b_ ** 2, 5 * (a_ ** 2 - a_ * b_ - b_ ** 2) ** 2, 5 * (a_ ** 2 + a_ * b_ - b_ ** 2) ** 2
        cu = sp.expand((Uv * Uv.T).charpoly(xx).as_expr())
        which = [s for s, P_ in (('-', Pm), ('+', Pp)) if sp.expand(cu - xx * (xx ** 2 - S5 * xx + P_) ** 2) == 0]
        # m_k^2 = 4 (a sin(2 pi k/5) + s b sin(4 pi k/5))^2 = -(a (z^k - z^-k) + s b (z^2k - z^-2k))^2
        mk = {}
        for s in (1, -1):
            vals = [sp.rem(sp.expand(-(a_ * (zz ** k - zz ** (5 - k)) + s * b_ * (zz ** (2 * k % 5) - zz ** ((-2 * k) % 5))) ** 2), PHI5, zz) for k in (1, 2)]
            ssum = sp.rem(sp.expand(vals[0] + vals[1]), PHI5, zz); sprod = sp.rem(sp.expand(vals[0] * vals[1]), PHI5, zz)
            mk[s] = (sp.expand(ssum - S5) == 0, [sg for sg, P_ in (('-', Pm), ('+', Pp)) if sp.expand(sprod - P_) == 0])
        out(f'     x (x^2 - S x + P)^2 with S = 5 a^2 + 5 b^2 and P = 5 (a^2 {which[0] if which else "?"} a b - b^2)^2: {bool(which)}')
        out(f'     m_k = 2 |a sin(2 pi k/5) + s b sin(4 pi k/5)|, k = 1, 2: m_1^2 + m_2^2 = S and (m_1 m_2)^2 = 5 (a^2 -+ a b - b^2)^2 for s = +1: {mk[1]}, s = -1: {mk[-1]}')
        if nmG == 'c5': P4[nmG] = (e, sorted([str(pu_), str(sp.factor(pu_.subs(b_, -b_)))]), pd_ == pe_, bool(which))
        if nmG == 'c5':
            # the table in the modes
            Mm = {}
            for (eq, kq, _), vq in mQ:
                for (eu, ku, _), vu in mU:
                    val = sp.rem(sp.expand(sum(vq[QU[s]] * Uv[s, t] * vu[UC[t]] for s in range(5) for t in range(5)) / 5), PHI5, zz)
                    if val != 0: Mm[(kq, ku)] = val
            out('     the up-type table in the modes of c5 (Q mode k, u^c mode l): nonzero at', sorted(Mm), ': Q mode k joins u^c mode -k only; mode 0 (the invariant state) joins nothing')
            for (k, l), val in sorted(Mm.items()):
                m2 = sp.rem(sp.expand(val * val.subs(zz, zz ** 4)), PHI5, zz)
                fits = [(kk, s_) for kk in (1, 2) for s_ in (1, -1) if sp.rem(sp.expand(m2 + (a_ * (zz ** kk - zz ** (5 - kk)) + s_ * b_ * (zz ** (2 * kk % 5) - zz ** ((-2 * kk) % 5))) ** 2), PHI5, zz) == 0]
                z1 = sp.sqrt(5)
                num = lambda aa, bb: sp.nsimplify(sp.simplify(m2.subs({a_: aa, b_: bb}).subs({zz ** 3: -1 - zz - zz ** 2 - zz ** 4}).subs(zz, rou(5, 1))))
                out(f'        ({k},{l}): |entry|^2 = 4 (a sin(2 pi k/5) + s b sin(4 pi k/5))^2 with (k, s) = {fits};  = {num(1, 0)} at a = 1, b = 0;  {num(0, 1)} at a = 0, b = 1')
            FACT['P4 modes'] = sorted(Mm)
    r5 = sp.sqrt(5)
    out('  a alone: m^2 = 5 (5 +- sqrt5)/10 ... exactly x^2 - 5 a^2 x + 5 a^4 = 0: m_1/m_2 =', sp.nsimplify(sp.sqrt(sp.radsimp((5 + r5) / (5 - r5)))), '=', float(sp.sqrt((5 + r5) / (5 - r5))), '(the golden ratio:', sp.simplify(sp.radsimp((5 + r5) / (5 - r5)) - ((1 + r5) / 2) ** 2) == 0, ')')
    out('  a = b: P = 5 a^4 as well (ratio the golden ratio);  P = 0 (one more massless pair) at b/a = (-1 +- sqrt5)/2 or its negative: the only place the ring of five gives a large ratio is a tuned b/a')
    FACT['P4'] = P4

    # ---------------------------------------------------------------- 5  P5
    out('\n=== 5. P5: the turn of three ===')
    b7 = act(gNi, tuple(int(v) for v in I8[6])); b8 = act(gNi, tuple(int(v) for v in I8[7]))
    LT = tits(b7, eps) * tits(b8, eps)                     # core's S[7] @ S[8]: s_8 applied first
    okT = all(LT.img[r][1] == act(PT, r) for r in ROOTS)
    out(f'  the turn of three of run 1959 (the matrix S[7] S[8] of core, s_8 applied first, carried to the tick\'s frame) = the mirrors {nm(b7)} and {nm(b8)}; its lift gives it on the roots: {okT}; order {LT.order()};')
    out('     places:', {k: nm(LT.img[CHI[k]][1]) for k in PN}, '; Q:', {nm(r): nm(LT.img[r][1]) for r in QU})
    pure = all(LT.img[r][1] in st for _, st in SETS for r in st)
    out(f'     it keeps each of the sets (Q, u^c, e^c, five-bars, the ten, the movers): {pure}')
    out('  the turn of three from the mirrors 1>2, 2>3 (c3): places', {k: nm(c3.img[CHI[k]][1]) for k in PN}, '; order', c3.order(), '; the lift above is the mirrors in the other order; the same turn of the roots as its inverse:', all(c3.img[r][1] == LT.inv().img[r][1] for r in ROOTS))
    P5 = {}
    for nmG, G_ in ((('run 1959\'s turn', LT),) if pure else ()) + (('c3', c3),):
        rings3 = {nmS: ring_info(G_, st) for nmS, st in SETS}
        out(f'  {nmG}: rings (length, sign product):', rings3)
        phi, e = invariant_field(G_, (a_, c_, d_, e_), (LB0[('1', '2')], LB0[('4', 'X')], LB0[('1', '4')], LB0[('1', 'X')]))
        if phi is None: out('     no invariant: sign product', e); continue
        out('     invariant amounts: a on the triangle, c on {4,X}, d on {k,4}, e on {k,X}:', {nm(r): str(v) for r, v in sorted(phi.items(), key=lambda t: [IDX[p] for p in places(t[0])])})
        ac = {r: v.subs({d_: 0, e_: 0}) for r, v in phi.items()}; ac = {r: v for r, v in ac.items() if v != 0}
        Uv, Dv, Ev = tables(ac); pu_, pd_, pe_ = spec(Uv), spec(Dv), spec(Ev)
        out(f'     a and c: up mass^2: {pu_} = 0;  down: {pd_} = 0;  lepton the same: {pd_ == pe_}')
        Uf, Df, Ef = tables(phi); puf = spec(Uf)
        out(f'     a, c, d, e: up mass^2: {puf} = 0')
        # keep one sector: Q sector w, u^c sector w*, with places 4, X
        sQ, sU, sQD, sDC, sEC, sLM = (sector_basis([(G_, 3)], st) for st in (QU, UC, QD, DC, EC, LM))
        res = {}
        for nmK, kq, ku in (('Q: w and 4, X; u^c: w* and 4, X', 'w', 'w*'), ('the invariant state and 4, X', None, None)):
            Qk = [(l, v) for l, v in sQ if (lname(l[0]) == kq if kq else lname(l[0]) == '1')]; Uk = [(l, v) for l, v in sU if (lname(l[0]) == ku if ku else lname(l[0]) == '1')]
            QDk = [(l, v) for l, v in sQD if (lname(l[0]) == kq if kq else lname(l[0]) == '1')]; ECk = [(l, v) for l, v in sEC if (lname(l[0]) == kq if kq else lname(l[0]) == '1')]
            if kq:   # 4 and X are fixed (label 1): add them
                Qk += [(l, v) for l, v in sQ if lname(l[0]) == '1' and len(v) == 1]; Uk += [(l, v) for l, v in sU if lname(l[0]) == '1' and len(v) == 1]
                QDk += [(l, v) for l, v in sQD if lname(l[0]) == '1' and len(v) == 1]; ECk += [(l, v) for l, v in sEC if lname(l[0]) == '1' and len(v) == 1]
            res[nmK] = (str(spec(proj(Uv, QU, UC, Qk, Uk))), str(spec(proj(Dv, QD, DC, QDk, sDC))), str(spec(proj(Ev, EC, LM, ECk, sLM))), str(spec(proj(Uf, QU, UC, Qk, Uk))))
            out(f'     keeping {nmK} ({len(Qk)} generations), amounts a, c: up {res[nmK][0]} = 0; down {res[nmK][1]} = 0; lepton {res[nmK][2]} = 0;   with d, e too: up {res[nmK][3]} = 0')
        P5[nmG] = (str(pu_), str(pd_), pd_ == pe_, str(puf), str(sorted(res.items())), str(sorted(rings3.items())))
    FACT['P5'] = (okT, pure, P5 if not pure else {k: v for k, v in P5.items()})

    # ---------------------------------------------------------------- 6  two mirrors
    out('\n=== 6. Two mirrors at once: 1~2 and 3~4, X left: five places -> three generations ===')
    n34 = mirror('3', '4')
    out('  the two lifts commute:', n12 * n34 == n34 * n12, '; order of the product:', (n12 * n34).order())
    two = [(n12, 4), (n34, 4)]
    sQ, sU, sQD, sDC, sEC, sLM, sH = (sector_basis(two, st) for st in (QU, UC, QD, DC, EC, LM, LBL))
    out('  sectors (eigenvalue of the mirror 1,2; of the mirror 3,4): Q:', labs(sQ)); out('     five-bars (d^c):', labs(sDC)); out('     amounts (opposites):', labs(sH))
    KQ = {('i', '1'), ('1', 'i'), ('1', '1')}; KU = {('-i', '1'), ('1', '-i'), ('1', '1')}
    Qk, Uk, QDk, DCk, ECk, LMk = keep(sQ, KQ), keep(sU, KU), keep(sQD, KQ), keep(sDC, KU), keep(sEC, KQ), keep(sLM, KU)
    out(f'  kept: Q, e^c: sectors (i,1), (1,i), (1,1): {labs(Qk)};  u^c: (-i,1), (1,-i), (1,1);  five-bars with the opposite eigenvalues: {labs(DCk)}')
    inv = [v for l, v in sH if tuple(lname(t) for t in l) == ('1', '1')]
    out('  amounts invariant under both mirrors:', [sorted(nm(x) for x in v) for v in inv], ': only the two on {1,2} and {3,4}')
    phi2 = {LB0[('1', '2')]: a_, LB0[('3', '4')]: b_}
    U2, D2, E2 = tables(phi2)
    Up2, Dn2, Le2 = proj(U2, QU, UC, Qk, Uk), proj(D2, QD, DC, QDk, DCk), proj(E2, EC, LM, ECk, LMk)
    out('  amounts a on {1,2}, b on {3,4}: the 3 x 3 up-type table (rows Q I, II, X; columns u^c I, II, X), entries in size:', Up2.applyfunc(sp.Abs).tolist())
    out('     down-type table (rows Q I, II, X; columns', labs(DCk), '), sizes:', Dn2.applyfunc(sp.Abs).tolist())
    out('     lepton table, sizes:', Le2.applyfunc(sp.Abs).tolist())
    s_up, s_dn, s_le = spec(Up2), spec(Dn2), spec(Le2)
    out(f'     up mass^2: {s_up} = 0;  down: {s_dn} = 0;  lepton: {s_le} = 0;   unprojected: up {spec(U2)}, down {spec(D2)}')
    # which amount sectors join which kept sectors (all ten amounts)
    Hs = {LB0[p]: sp.Symbol('k' + ''.join(p), real=True) for p in PAIRS}; HsP = {p: Hs[LB0[p]] for p in PAIRS}
    Uall, Dall, Eall = tables(Hs); UpA = proj(Uall, QU, UC, Qk, Uk)
    out('  all ten amounts (not required invariant), the 3 x 3 up-type table between the kept sectors (k_ij the amount on the opposite on {i,j}):')
    for p_ in range(3): out('       ', [str(sp.factor(UpA[p_, q_])) for q_ in range(3)])
    out('     so I-I needs the amount on {1,2}, II-II on {3,4}; I-II, I-X, II-X need amounts that the mirrors do NOT leave alone (their sectors (-i,i), (-i,1), (1,-i) etc.); X-X: none')
    ring_a, _ = invariant_field(c5, (sp.Integer(1), sp.Integer(0)), (LB0[('1', '2')], LB0[('1', '3')]))
    UpR = UpA.subs({HsP[p]: ring_a.get(LB0[p], 0) for p in PAIRS}, simultaneous=True)
    svr = sorted(np.sqrt(np.abs(np.linalg.eigvalsh(np.array((UpR * UpR.H).applyfunc(sp.simplify).tolist(), dtype=complex)))), reverse=True)
    DnA = proj(Dall, QD, DC, QDk, DCk); DnR = DnA.subs({HsP[p]: ring_a.get(LB0[p], 0) for p in PAIRS}, simultaneous=True)
    svd_ = sorted(np.sqrt(np.abs(np.linalg.eigvalsh(np.array((DnR * DnR.H).applyfunc(sp.simplify).tolist(), dtype=complex)))), reverse=True)
    out('  GUIDE (sizes only, not a result): the ring-of-five amounts (a = 1 on the five neighbouring pairs) seen through the two mirrors: up', [round(float(t), 6) for t in svr], ' exact mass^2:', spec(UpR), '; down', [round(float(t), 6) for t in svd_])
    # neutral
    phiN = {LB0[('1', '2')]: sp.Integer(7), LB0[('3', '4')]: sp.Integer(11)}; phiN.update(conj_field(phiN, eps))
    FN = form(NEU, NEUC, phiN, eps); sN, sNC = sector_basis(two, NEU), sector_basis(two, NEUC)
    KR = KQ | {('i', 'i')}; KC = KU | {('-i', '-i')}
    resN = {}
    for nmK, kr, kc in (('(1,1) only', {('1', '1')}, {('1', '1')}), ('(1,1), (i,1), (1,i), (i,i)', KR, KC)):
        R_, C_ = keep(sN, kr), keep(sNC, kc); Mn = proj(FN, NEU, NEUC, R_, C_); rk = crank(Mn); ker = Mn.nullspace()
        Lcols = [q for q, (_, u) in enumerate(C_) if all(TL[x].kind == 'L' for x in u)]
        lightL = sp.Matrix([[kv[q] for kv in ker] for q in Lcols]).rank() if ker and Lcols else 0
        resN[nmK] = (len(R_), rk, len(C_) - rk, len(Lcols), lightL)
        out(f'  neutral table (amounts 7 on {{1,2}}, 11 on {{3,4}} and conjugates; unprojected rank {crank(FN)}), kept {nmK}: {len(R_)} states, rank {rk}, without mass {len(C_) - rk}; neutral doublet members kept {len(Lcols)}, without mass {lightL}')
    FACT['two'] = (str(s_up), str(s_dn), str(s_le), str(UpA.applyfunc(sp.Abs).tolist()) if False else '', [sorted(nm(x) for x in v) for v in inv], str(sorted(resN.items())), [round(float(t), 6) for t in svr], [round(float(t), 6) for t in svd_])
    return FACT

F0 = RUN(EPS0, 'the standard choice of the bracket\'s sign', say)
say('\n=== 7. Hostile check: other choices of the bracket\'s sign ===')
random.seed(1966)
alt = []
o1 = list(range(8)); random.shuffle(o1); alt.append((f'order {o1}', make_eps(o1)))
o2 = list(range(8)); random.shuffle(o2); fl = {}
for r in ROOTS:
    if r not in fl: fl[r] = fl[neg(r)] = random.choice((1, -1))
alt.append((f'order {o2} + even flips', make_eps(o2, fl)))
o3 = list(range(8)); random.shuffle(o3); fl3 = {r: random.choice((1, -1)) for r in ROOTS}
alt.append((f'order {o3} + any flips', make_eps(o3, fl3)))
for name, eps in alt:
    F1 = RUN(eps, name, lambda *a: None)
    difs = [k for k in F0 if F0[k] != F1[k]]
    say(f'  {name}: facts identical to the standard choice: {not difs}' + (f'; differing: {difs}' if difs else ''))
    for k in difs: say(f'     {k}: standard {str(F0[k])[:600]}'); say(f'     {k}: this one {str(F1[k])[:600]}')
open(os.path.join(HERE, 'out.txt'), 'w').write('\n'.join(LOG) + '\n')
