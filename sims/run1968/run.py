"""Run 1968: 'five minus two' (a joining root on a pair of places) and 'two places as one' (lifted mirrors) present at once.
Exact (integers, Fractions, sympy). Tick's-frame labels, the standard order. The preamble, the bracket's sign, Tits' lift,
the tables and the sectors are run 1966's code, copied (lines 6 to 223 of sims/run1966/run.py). Writes only into this folder."""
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
def gname(vec):
    """Name of a kept state by the places it sits on."""
    ps = sorted(set(tuple(places(x)) for x in vec), key=lambda t: [IDX[q] for q in t])
    return '(' + '~'.join(''.join(p) for p in ps) + ')' if len(ps) > 1 else ''.join(ps[0])
def cl(M): return M.applyfunc(lambda t: sp.factor(sp.simplify(t)))
def massrows(M, names):
    return [names[i] for i in range(M.rows) if any(sp.simplify(x) != 0 for x in M.row(i))]
def masscols(M, names):
    return [names[j] for j in range(M.cols) if any(sp.simplify(x) != 0 for x in M.col(j))]
def subsK(M, phi):
    return M.subs({KSYM[p]: phi.get(p, 0) for p in PAIRS}, simultaneous=True)
def sizes(M): return [[str(sp.simplify(sp.sqrt(sp.expand(x * sp.conjugate(x))))) for x in M.row(i)] for i in range(M.rows)]

say('Run 1968. Picture A (a joining root on a pair of places) and picture B (lifted mirrors) at once. Exact; tick\'s-frame labels; one colour; bracket sign: the standard choice.')
say('v: amount on the joining root (on its opposite for the up type, the conjugate on the root for down and lepton). Kept sectors (run 1966): Q, e^c: i and 1; u^c, five-bars: -i and 1.')

# ---------------------------------------------------------------- 1
say('\n=== 1. One mirror, the joining root on {4,X} ===')
J = ('4', 'X'); part1 = {}
for P in PAIRS:
    n = mirror(*P); ov = len(set(P) & set(J))
    fixed = [p for p in PAIRS if n.img[LB0[p]] == (1, LB0[p])]
    vfix = n.img[LB0[J]] == (1, LB0[J]); vimg = n.img[LB0[J]]
    sQ, sU, sQD, sDC, sEC, sLM = (sector_basis([(n, 4)], st) for st in (QU, UC, QD, DC, EC, LM))
    Qk, Uk = keep(sQ, {('i',), ('1',)}), keep(sU, {('-i',), ('1',)})
    QDk, DCk = keep(sQD, {('i',), ('1',)}), keep(sDC, {('-i',), ('1',)}); ECk, LMk = keep(sEC, {('i',), ('1',)}), keep(sLM, {('-i',), ('1',)})
    gn = [gname(v) for _, v in Qk]; un = [gname(v) for _, v in Uk]; fn = [gname(v) for _, v in DCk]
    UpA, DnA, LeA = proj(UALL, QU, UC, Qk, Uk), proj(DALL, QD, DC, QDk, DCk), proj(EALL, EC, LM, ECk, LMk)
    others = [p for p in fixed if p not in (P, J)]
    sets = [('v alone', {J: v_})]
    if P != J: sets.append(('v and a on the mirror\'s pair', {J: v_, P: a_}))
    full = {J: v_}; 
    if P != J: full[P] = a_
    for s_, p in zip((c1_, c2_, c3_), others): full[p] = s_
    sets.append(('v and all amounts the mirror fixes (' + ', '.join(f'{s_} on {"".join(p)}' for p, s_ in full.items() if p != J) + ')', full))
    res = []
    for nmS, phi in sets:
        U_, D_, E_ = cl(subsK(UpA, phi)), cl(subsK(DnA, phi)), cl(subsK(LeA, phi))
        res.append((nmS, spec(U_), spec(D_), spec(E_), crank(U_), crank(D_), crank(E_), massrows(U_, gn), masscols(U_, un), massrows(D_, gn), masscols(D_, fn), massrows(E_, gn), sizes(U_), sizes(D_)))
    part1[P] = (ov, vfix, res)
    if P in (('1', '2'), ('3', '4'), ('3', 'X'), ('4', 'X')):
        say(f'  --- mirror {P[0]}~{P[1]} ({["inside the three", "across: shares one place with {4,X}", "the joining pair itself"][ov]}); generations kept (Q, e^c): {gn}; five-bars kept: {fn}')
        say(f'      the mirror on the joining root\'s vector: {nm(LB0[J])} -> {vimg[0]:+d} {nm(vimg[1])}; fixed: {vfix}; amounts fixed by the mirror: {["".join(p) for p in fixed]}')
        for (nmS, su, sd, sl, ru, rd, rl, mu, mcu, md, mcd, ml, szu, szd) in res:
            say(f'      {nmS}:')
            say(f'         up mass^2: {su} = 0, rank {ru}; Q with a term: {mu}, u^c with a term: {mcu}')
            say(f'         down mass^2: {sd} = 0, rank {rd}; Q with a term: {md}, five-bars with a term: {mcd}')
            say(f'         lepton mass^2: {sl} = 0, rank {rl}; e^c with a term: {ml};  lepton = down: {sl == sd}')
            if nmS != sets[-1][0] or P == J: say(f'         up table, sizes (rows {gn}): {szu}'); say(f'         down table, sizes (columns {fn}): {szd}')
byov = defaultdict(set)
for P, (ov, vfix, res) in part1.items(): byov[ov].add((vfix, tuple((r[0][:9], str(r[1]), str(r[2]), str(r[3]), r[4], r[5], r[6], len(r[7]), len(r[9])) for r in res)))
say('  all ten mirrors with the joining root on {4,X}, by how many places the mirror\'s pair shares with {4,X}: number of different results (polynomials, ranks, counts):', {ov: len(s) for ov, s in sorted(byov.items())}, '(mirrors by class: 3 inside, 6 across, 1 the pair itself)')
say(f'  [{time.time() - T0:.0f} s]')

# ---------------------------------------------------------------- 2
say('\n=== 2. Two mirrors (15 choices of two disjoint pairs), the joining root on each of the ten pairs: 150 cases ===')
say('  Symmetry (argued): a permutation of the five places is a product of mirrors; its lift is an automorphism of the bracket that keeps each kind, colour and charge,')
say('  carries a mirror\'s lift to the lift of the carried mirror or to its inverse (the sign of one root vector), and an amount to an amount up to sign. So cases related by a')
say('  permutation have the same spectra once i and -i are exchanged (complex conjugation, CRY-1698) and signs of amounts are freed. Orbits of (two pairs, left place k; joining pair J):')
say('  A: J is one of the mirrors\' pairs (30); B: J has one place of each mirror pair (60); C: J = {k, a place of a mirror pair} (60). Checked below on all 150, not assumed.')
KQ = {('i', '1'), ('1', 'i'), ('1', '1')}; KU = {('-i', '1'), ('1', '-i'), ('1', '1')}
TWO = [(p, q) for p, q in itertools.combinations(PAIRS, 2) if not set(p) & set(q)]
assert len(TWO) == 15
def variants(poly):
    out = set()
    for sw in (False, True):
        for sg in (1, -1):
            q = poly.subs({a_: b_, b_: a_}, simultaneous=True) if sw else poly
            out.add(str(sp.factor(sp.expand(q.subs(a_, sg * a_)))))
    return min(out)
classes = defaultdict(lambda: defaultdict(set)); rep = {}; ncase = Counter()
for (P1, P2) in TWO:
    n1, n2 = mirror(*P1), mirror(*P2)
    assert n1 * n2 == n2 * n1
    two = [(n1, 4), (n2, 4)]
    sQ, sU, sQD, sDC, sEC, sLM = (sector_basis(two, st) for st in (QU, UC, QD, DC, EC, LM))
    Qk, Uk, QDk, DCk, ECk, LMk = keep(sQ, KQ), keep(sU, KU), keep(sQD, KQ), keep(sDC, KU), keep(sEC, KQ), keep(sLM, KU)
    assert len(Qk) == len(Uk) == len(QDk) == len(ECk) == 3 and len(DCk) == len(LMk) == 4
    gn = [gname(v) for _, v in Qk]; fn = [gname(v) for _, v in DCk]
    UpA, DnA, LeA = proj(UALL, QU, UC, Qk, Uk), proj(DALL, QD, DC, QDk, DCk), proj(EALL, EC, LM, ECk, LMk)
    kleft = [k for k in PN if k not in P1 + P2][0]
    for Jp in PAIRS:
        if Jp in (P1, P2): c = 'A'; Pa, Pb = (P1, P2) if Jp == P1 else (P2, P1); phi = {Jp: v_, Pb: b_}
        elif kleft in Jp: c = 'C'; Pa, Pb = (P1, P2) if set(Jp) & set(P1) else (P2, P1); phi = {Jp: v_, Pa: a_, Pb: b_}
        else: c = 'B'; Pa, Pb = P1, P2; phi = {Jp: v_, Pa: a_, Pb: b_}
        ncase[c] += 1
        U_, D_, E_ = cl(subsK(UpA, phi)), cl(subsK(DnA, phi)), cl(subsK(LeA, phi))
        U0, D0, E0 = cl(subsK(UpA, {Jp: v_})), cl(subsK(DnA, {Jp: v_})), cl(subsK(LeA, {Jp: v_}))
        su, sd, sl = spec(U_), spec(D_), spec(E_); su0, sd0, sl0 = spec(U0), spec(D0), spec(E0)
        for key, val in (('up', variants(su)), ('down', variants(sd)), ('lepton', variants(sl)), ('up, v alone', str(su0)), ('down, v alone', str(sd0)), ('lepton, v alone', str(sl0)),
                         ('ranks (up, down, lepton)', (crank(U_), crank(D_), crank(E_))), ('ranks, v alone', (crank(U0), crank(D0), crank(E0))), ('v fixed by both mirrors', n1.img[LB0[Jp]] == (1, LB0[Jp]) and n2.img[LB0[Jp]] == (1, LB0[Jp]))):
            classes[c][key].add(val)
        if c not in rep: rep[c] = (P1, P2, kleft, Jp, Pa, Pb, gn, fn, U_, D_, E_, su, sd, sl, U0, D0)
say('  cases by class:', dict(ncase))
for c in 'ABC':
    P1, P2, kleft, Jp, Pa, Pb, gn, fn, U_, D_, E_, su, sd, sl, U0, D0 = rep[c]
    say(f'  --- class {c}: e.g. mirrors {"".join(P1)}, {"".join(P2)}, left place {kleft}, joining root on {"".join(Jp)}; amounts: v on {"".join(Jp)}' + (f', a on {"".join(Pa)}' if c != 'A' else '') + f', b on {"".join(Pb)}; generations {gn}; five-bars kept {fn}')
    say('      number of different results over the class (after freeing a <-> b and the sign of a):', {k: len(s) for k, s in classes[c].items()})
    for k in ('v fixed by both mirrors', 'up', 'down', 'lepton', 'ranks (up, down, lepton)', 'up, v alone', 'down, v alone', 'lepton, v alone', 'ranks, v alone'):
        say(f'      {k}: {sorted(classes[c][k], key=str)}')
    say(f'      up table (rows Q, columns u^c, both {gn}):'); 
    for i in range(3): say('         ', [str(x) for x in U_.row(i)])
    say(f'      down table (rows Q {gn}, columns five-bars {fn}):')
    for i in range(3): say('         ', [str(x) for x in D_.row(i)])
    say(f'      lepton table equal to the down table in sizes: {sizes(E_) == sizes(D_)}')
    # distinct, non-zero?
    pu = sp.Poly(sp.expand(su), xx); disc = sp.factor(sp.discriminant(pu.as_expr(), xx)); c0 = sp.factor(pu.all_coeffs()[-1])
    say(f'      up: product of the three mass^2 (up to sign): {c0};  discriminant of the mass^2 polynomial: {disc}')
    pd_ = sp.Poly(sp.expand(sd), xx); say(f'      down: product of the three mass^2: {sp.factor(pd_.all_coeffs()[-1])};  discriminant: {sp.factor(sp.discriminant(pd_.as_expr(), xx))}')
    G = (U_ * U_.H).applyfunc(lambda t: sp.expand(sp.simplify(t))); Gd = (D_ * D_.H).applyfunc(lambda t: sp.expand(sp.simplify(t)))
    say(f'      per generation, (U U^+)_gg + (D D^+)_gg: {[str(sp.factor(G[i, i] + Gd[i, i])) for i in range(3)]};  U U^+ + D D^+ diagonal: {all(sp.simplify(G[i, j] + Gd[i, j]) == 0 for i in range(3) for j in range(3) if i != j)}')
    for nmv, vals in (('a = 3, b = 5, v = 7', {a_: 3, b_: 5, v_: 7}), ('a = 100, b = 1, v = 10 (a GUIDE to shape only)', {a_: 100, b_: 1, v_: 10}), ('a = 1, b = 100, v = 10 (GUIDE)', {a_: 1, b_: 100, v_: 10})):
        ru = sorted((float(sp.sqrt(abs(r))) for r in sp.Poly(su.subs(vals), xx).nroots(n=30)), reverse=True); rd = sorted((float(sp.sqrt(abs(r))) for r in sp.Poly(sd.subs(vals), xx).nroots(n=30)), reverse=True)
        say(f'      sizes at {nmv}: up {[round(t, 5) for t in ru]}; down = lepton {[round(t, 5) for t in rd]}')
say(f'  [{time.time() - T0:.0f} s]')

# ---------------------------------------------------------------- 3
say('\n=== 3. Picture A\'s mover 4>X and picture B\'s mirror on {4,X} ===')
beta = MOV[('4', 'X')]; nb = neg(beta); sb = sgm(eps, beta)
RI = {r: i for i, r in enumerate(ROOTS)}
def ad_root(b):
    """ad(E_b) on the 248: root vectors 0..239, H_1..H_8 (H_i = the coroot of simple root i) 240..247."""
    A = np.zeros((248, 248), dtype=np.int64)
    for g in ROOTS:
        ip = inner(g, b)
        if ip == -1: A[RI[add(g, b)], RI[g]] = eps(b, g)
        elif ip == -2:
            for i in range(8): A[240 + i, RI[g]] = sgm(eps, b) * b[i]
    cb = CARTAN.dot(np.array(b))
    for i in range(8): A[RI[b], 240 + i] = -int(cb[i])
    return A
I248 = np.eye(248, dtype=np.int64)
Ae = ad_root(beta); Af = sb * ad_root(nb)
def expn(A):
    A2 = A @ A; assert not (A @ A2).any() and not (A2 % 2).any()
    return I248 + A + A2 // 2
Hb = Ae @ Af - Af @ Ae
okH = all(Hb[RI[g], RI[g]] == inner(g, beta) for g in ROOTS) and not (Hb - np.diag(np.diag(Hb))).any()
say(f'  e = the root vector of the mover 4>X ({nm(beta)}), f = sgm E_(-root) (the mover X>4); [e, f] acts on E_g as <g, mover>: {okH}; (ad e)^3 = 0, (ad f)^3 = 0')
N = expn(Ae) @ expn(-Af) @ expn(Ae)
n4X = mirror('4', 'X')
okN = all(N[RI[n4X.img[g][1]], RI[g]] == n4X.img[g][0] and np.count_nonzero(N[:, RI[g]]) == 1 for g in ROOTS)
say(f'  exp(ad e) exp(-ad f) exp(ad e), multiplied out on the 248, is run 1966\'s mirror of places 4, X on every root vector: {okN}')
X = Ae - Af; X2 = X @ X
minpoly = not (X @ (X2 + I248) @ (X2 + 4 * I248)).any()
R12 = 3 * (X2 + I248) @ (X2 + 4 * I248) - X2 @ (X2 + I248) - 4 * X @ X2 @ (X2 + 4 * I248)
say(f'  X = ad(e - f) (the mover\'s field with amount 1 and its conjugate on the opposite): X (X^2 + 1)(X^2 + 4) = 0: {minpoly}; so exp(t X) = P0 + (cos t + X sin t) P1 + (cos 2t + (X/2) sin 2t) P2,')
say(f'     and exp((pi/2) X) = P0 + X P1 - P2 equals the mirror exactly: {not (R12 - 12 * N).any()}   [the mirror of 4, X is the quarter turn generated by the mover\'s own field]')
Ni = np.array(sp.Matrix(N.tolist()).inv().tolist(), dtype=object) if False else None
N4 = N @ N @ N @ N; Ninv = N @ N @ N
say(f'  n^4 = 1 on the 248: {not (N4 - I248).any()};  n (ad e) n^-1 = -(ad f): {not (N @ Ae @ Ninv + Af).any()};  n commutes with ad e: {not (N @ Ae - Ae @ N).any()};  n commutes with ad(e - f): {not (N @ X - X @ N).any()};  n (e + f) n^-1 = -(e + f): {not (N @ (Ae + Af) @ Ninv + (Ae + Af)).any()}')
say(f'     on root vectors: n E_(4>X) = {n4X.img[beta][0]:+d} E_({nm(n4X.img[beta][1])}), n E_(X>4) = {n4X.img[nb][0]:+d} E_({nm(n4X.img[nb][1])})')
say('  the mover 4>X under the ten mirrors (n E_mover = sign E_...):', {''.join(P): f'{mirror(*P).img[beta][0]:+d} {nm(mirror(*P).img[beta][1])}' for P in PAIRS})
say('     commutes with the mover\'s root vector:', [''.join(P) for P in PAIRS if mirror(*P).img[beta] == (1, beta)])
# picture A's sets
THREE = {'1', '2', '3'}
matter = [r for r in ROOTS if cls(r) == 'matter']
gen3 = [r for r in matter if set(places(r)) <= THREE]
onJ = [r for r in matter if set(places(r)) == {'4', 'X'}]
left = [r for r in matter if r not in set(gen3) and r not in set(onJ)]
sq = n4X * n4X
say(f'  picture A\'s sets among the 200 matter roots (both hands, all colours): the three generations (tens at 1, 2, 3; five-bars on pairs inside 1, 2, 3; opposites): {len(gen3)}; five-bar on {{4,X}} and opposite: {len(onJ)}; left-overs: {len(left)}')
say(f'     the mirror of 4, X: n = +1 on every root vector of the three generations: {all(n4X.img[r] == (1, r) for r in gen3)}; on the five-bar on {{4,X}}: {all(n4X.img[r] == (1, r) for r in onJ)}; n^2 = -1 on every left-over: {all(sq.img[r] == (-1, r) for r in left)}')
say(f'     the mover has product 0 with all of the three generations: {all(inner(r, beta) == 0 for r in gen3)}; product +-1 with every left-over: {all(abs(inner(r, beta)) == 1 for r in left)}')
say('     n on the left-overs (one colour):', {nm(r): f'{n4X.img[r][0]:+d} {nm(n4X.img[r][1])}' for r in (QU[3], QU[4], UC[3], UC[4], EC[3], EC[4]) + tuple(d for d in DC if set(places(d)) & {'4', 'X'} and set(places(d)) != {'4', 'X'})})
ev = Counter()
for r in ROOTS:
    ip = abs(inner(r, beta)); ev[(cls(r), ip)] += 1
say('     eigenvalues of X = ad(e - f) by the product with the mover (0: eigenvalue 0; 1: +-i in pairs; 2: +-2i): roots by (class, |product|):', dict(sorted(ev.items())))
# the mover's pairing as a mass table: tens against the opposites of tens
phiM = {beta: M_}; phiM.update(conj_field(phiM, eps))
def barvec(vec): return {neg(r): sp.conjugate(c) * (-sgm(eps, r)) for r, c in vec.items()}
for nmS, st in (('Q (charge 2/3)', QU), ('u^c', UC), ('e^c', EC), ('d^c (ten pairs)', DC), ('charged doublet members', LM)):
    stb = [neg(r) for r in st]; F = form(st, stb, phiM, eps)
    s_all = sector_basis([(n4X, 4)], st)
    out_ = []
    for lam in ('i', '-i', '1'):
        K = keep(s_all, {(lam,)}); Kb = [(l, barvec(v)) for l, v in K]
        Mk = proj(F, st, stb, K, Kb); out_.append(f'sector {lam}: {len(K)} states, mass^2 {spec(Mk)}')
    Koff = proj(F, st, stb, keep(s_all, {('i',)}), [(l, barvec(v)) for l, v in keep(s_all, {('-i',)})])
    say(f'  the mover\'s field M(e - f) as a pairing of {nmS} with their opposites: unprojected mass^2 {spec(F)};  ' + ';  '.join(out_) + f';  between sector i and the opposite of sector -i: {"nought" if Koff.is_zero_matrix else "not nought"}')
# both at once on the pair {4,X}: v, M, the mirror
say('  Both at once on {4,X} (from part 1, mirror 4~X): the joining root\'s amount v is fixed by the mirror; the three generations (places 1, 2, 3) are the mirror\'s sector 1 and keep')
say('     lepton and down terms v each; the left-overs are its sectors i and -i. Picture A: M(e - f) pairs both sectors (every left-over with a partner, mass M). Picture B: one sector is kept:')
say('     one ten (4~X) with an up-type term v with itself (it is the joining root\'s own pair) and three five-bars (k4~kX) with no term from v.')
# mover and the two mirrors 1~2, 3~4
n12, n34 = mirror('1', '2'), mirror('3', '4')
sM = sector_basis([(n12, 4), (n34, 4)], sorted(MOV.values(), key=lambda r: [IDX[p] for p in places(r)]))
say('  the mover 4>X against the two mirrors 1~2, 3~4: n12:', f'{n12.img[beta][0]:+d} {nm(n12.img[beta][1])}', '; n34:', f'{n34.img[beta][0]:+d} {nm(n34.img[beta][1])}', '; (n34)^2:', (n34 * n34).img[beta][0], '; sectors holding it:', [','.join(lname(t) for t in l) + ':' + '+'.join(sorted(nm(x) for x in v)) for l, v in sM if beta in v])
say(f'  [{time.time() - T0:.0f} s]')

# ---------------------------------------------------------------- hostile check: another sign of the bracket
say('\n=== 4. Check with another choice of the bracket\'s sign (part 2, classes and polynomials) ===')
random.seed(1968)
o1 = list(range(8)); random.shuffle(o1); fl = {r: random.choice((1, -1)) for r in ROOTS}
eps = make_eps(o1, fl)
UALL, DALL, EALL = tables({LB0[p]: KSYM[p] for p in PAIRS})
chk = defaultdict(lambda: defaultdict(set))
for (P1, P2) in TWO[::4]:
    n1, n2 = mirror(*P1), mirror(*P2); two = [(n1, 4), (n2, 4)]
    sQ, sU, sQD, sDC = (sector_basis(two, st) for st in (QU, UC, QD, DC))
    Qk, Uk, QDk, DCk = keep(sQ, KQ), keep(sU, KU), keep(sQD, KQ), keep(sDC, KU)
    UpA, DnA = proj(UALL, QU, UC, Qk, Uk), proj(DALL, QD, DC, QDk, DCk)
    kleft = [k for k in PN if k not in P1 + P2][0]
    for Jp in PAIRS:
        if Jp in (P1, P2): c = 'A'; Pa, Pb = (P1, P2) if Jp == P1 else (P2, P1); phi = {Jp: v_, Pb: b_}
        elif kleft in Jp: c = 'C'; Pa, Pb = (P1, P2) if set(Jp) & set(P1) else (P2, P1); phi = {Jp: v_, Pa: a_, Pb: b_}
        else: c = 'B'; Pa, Pb = P1, P2; phi = {Jp: v_, Pa: a_, Pb: b_}
        chk[c]['up'].add(variants(spec(cl(subsK(UpA, phi))))); chk[c]['down'].add(variants(spec(cl(subsK(DnA, phi)))))
say(f'  order {o1} with any flips of sign, 4 of the 15 mirror pairs (40 cases): up and down polynomials identical to the standard choice, class by class:', all(chk[c][k] <= classes[c][k] for c in 'ABC' for k in ('up', 'down')))
say(f'  [{time.time() - T0:.0f} s]')
open(os.path.join(HERE, 'out.txt'), 'w').write('\n'.join(LOG) + '\n')
