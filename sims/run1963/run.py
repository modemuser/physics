"""Run 1963: amounts on all ten neutral lepton-doublet roots at once, and on the movers: the whole table of masses.
Exact (integers, Fractions, sympy). Tick's-frame labels, the standard order. Two hands (CRY-1186): a table has rows = states of one
hand, columns = their opposites' sector in the other hand; entry (a, b) = eps(a, b) * (amount on the root r with a + b + r = 0).
Preamble and the sign cocycle are run 1959's. Writes only into this folder."""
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
random.seed(1963)
COCYCLES = [('standard', EPS0, None)]
for n in range(7):
    o = list(range(8)); random.shuffle(o)
    COCYCLES.append((f'order {o}', make_eps(o), None))
for n in range(4):                                       # rephasings with flip(-a) = flip(a): the pairing of a root with its opposite is kept
    o = list(range(8)); random.shuffle(o); fl = {}
    for r in ROOTS:
        if r not in fl: fl[r] = fl[neg(r)] = random.choice((1, -1))
    COCYCLES.append((f'order {o} + even flips', make_eps(o, fl), fl))
for n in range(4):                                       # arbitrary rephasings
    o = list(range(8)); random.shuffle(o); fl = {r: random.choice((1, -1)) for r in ROOTS}
    COCYCLES.append((f'order {o} + any flips', make_eps(o, fl), fl))

# ---- sectors ---------------------------------------------------------------------------------------
def sector_rows(charge, colour, gauge=False):
    rs = [r for r in ROOTS if TL[r].charge == charge and ckey(r) == colour and (gauge or cls(r) != 'gauge')]
    return sorted(rs, key=lambda r: (TL[r].kind, len(places(r)), [IDX[p] for p in places(r)]))
COLS3 = sorted(set(ckey(r) for r in ROOTS if TL[r].kind == 'Q'))
C0 = (0, 0, 0); C1 = COLS3[0]
SECT = {'lepton (charge +1)': (Fr(1), C0), 'down (charge -1/3, one colour)': (Fr(-1, 3), C1), 'up (charge +2/3, one colour)': (Fr(2, 3), C1), 'neutral': (Fr(0), C0)}
def table(rows, amounts, eps=EPS0, yb=0):
    """T[i, j] for row state a = rows[i] and column state b = -rows[j]... columns are the opposites of the rows, in the same order."""
    cols = [neg(r) for r in rows]
    T = sp.zeros(len(rows), len(cols))
    for i, a in enumerate(rows):
        for j, b in enumerate(cols):
            if add(a, b) == ZERO:
                if yb != 0: T[i, j] = eps(a, b) * inner(a, BVEC) * yb
            elif inner(a, b) == -1:
                r = neg(add(a, b))
                if r in amounts: T[i, j] = eps(a, b) * amounts[r]
    return T, cols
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
lam = sp.Symbol('x')
PRIMES = [p for p in range(101, 2000) if all(p % q for q in range(2, 45))]
def grank(T):
    """Rank with every amount set to a different prime (generic)."""
    sy = sorted(T.free_symbols, key=str)
    return frank(T.subs({x: PRIMES[(7 * i + 3) % len(PRIMES)] * (-1) ** i for i, x in enumerate(sy)}))
def blocks(T):
    n, m = T.shape; par = list(range(n + m))
    def f(i):
        while par[i] != i: par[i] = par[par[i]]; i = par[i]
        return i
    for i in range(n):
        for j in range(m):
            if T[i, j] != 0: par[f(i)] = f(n + j)
    g = defaultdict(lambda: ([], []))
    for i in range(n): g[f(i)][0].append(i)
    for j in range(m): g[f(n + j)][1].append(j)
    return sorted(g.values(), key=lambda b: (-(len(b[0]) + len(b[1])), b))
def svpoly(B):
    G = (B * B.T if B.rows <= B.cols else B.T * B).applyfunc(sp.expand)
    p = G.charpoly(lam).as_expr()
    return sp.factor(p) if (min(B.shape) <= 3 or len(B.free_symbols) <= 4) else sp.expand(p)
def short(p):
    s = str(p); return s if len(s) <= 420 else f'(a polynomial of degree {sp.degree(p, lam)} in x, {len(s)} characters; constant term {sp.factor(p.subs(lam, 0))})'
def report(title, rows, amounts, eps=EPS0, yb=0, maxb=9, quiet=False):
    T, cols = table(rows, amounts, eps, yb)
    bl = blocks(T); out = []
    zr = [nm(rows[b[0][0]]) for b in bl if not b[1]]; zc = [nm(cols[b[1][0]]) for b in bl if not b[0]]
    if not quiet: say(f'  {title}: {T.rows} x {T.cols}, nonzero entries {sum(1 for x in T if x != 0)}, rank {grank(T)}')
    for r_, c_ in bl:
        if not r_ or not c_: continue
        B = T.extract(r_, c_)
        if max(B.shape) <= maxb:
            p = svpoly(B); out.append((r_, c_, p))
            if not quiet: say(f'     rows {[nm(rows[i]) for i in r_]} x columns {[nm(cols[j]) for j in c_]}: mass^2 = x: {short(p)} = 0' + (f'  (+ {abs(B.rows - B.cols)} without a partner)' if B.rows != B.cols else ''))
        else:
            out.append((r_, c_, None))
            if not quiet: say(f'     rows {[nm(rows[i]) for i in r_]} x columns {[nm(cols[j]) for j in c_]}: block {B.shape}, rank {grank(B)}')
    if not quiet: say(f'     with no entry at all: rows {zr}; columns {zc}')
    return T, cols, out

ROWS = {k: sector_rows(*v) for k, v in SECT.items()}
say('=== 0. The sectors ===')
for k, rs in ROWS.items(): say(f'  {k}: {len(rs)} states:', dict(Counter(TL[r].kind for r in rs)))
assert [len(v) for v in ROWS.values()] == [15, 15, 10, 40]
say('  five chi and the ten: <neutral L on {i,j}, chi_k> = 0 for k on the pair, -1 for the three others:', all(inner(L0[p], CHI[k]) == (0 if k in p else -1) for p in PAIRS for k in PN))

NEU = ROWS['neutral']
say('  the 40 neutral colourless roots (ten, their opposites, 20 movers): rank of their span', frank(sp.Matrix([list(r) for r in NEU])), '; closed under sums that are roots:', all(add(x, y) in NEU for x in NEU for y in NEU if inner(x, y) == -1),
    '; each has product -1 with', sorted(set(sum(1 for y in NEU if inner(x, y) == -1) for x in NEU)), 'others: the roots of a D5 (so(10)) on the five places; the movers are its A4, the ten are its antisymmetric pairs')
# ---- 1. the complete tables --------------------------------------------------------------------------
say('\n=== 1. The complete tree-level tables: a symbol on each of the ten, on each opposite, on each of the 20 movers ===')
H = {p: sp.Symbol('h' + p[0] + p[1]) for p in PAIRS}; HB = {p: sp.Symbol('k' + p[0] + p[1]) for p in PAIRS}
MS = {k: sp.Symbol('m' + k[0] + k[1]) for k in MOV}
ALL = {}
for p in PAIRS: ALL[L0[p]] = H[p]; ALL[LB0[p]] = HB[p]
for k, r in MOV.items(): ALL[r] = MS[k]
random.seed(7); GEN = {s: sp.Integer(random.choice([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71])) * random.choice((1, -1)) for s in ALL.values()}
for k, rs in ROWS.items():
    T, cols = table(rs, ALL)
    use = Counter();
    for x in T:
        if x != 0: use[('h (ten)' if str(x).lstrip('-')[0] == 'h' else 'k (opposite)' if str(x).lstrip('-')[0] == 'k' else 'mover')] += 1
    mult = Counter(Counter(str(x).lstrip('-') for x in T if x != 0).values())
    say(f'  {k}: {T.rows} x {T.cols}; nonzero {sum(use.values())} by amount {dict(use)}; times each amount enters {dict(mult)}; rank at generic amounts {frank(T.subs(GEN))}'
        + (f"; antisymmetric as a table over pairs of states: {all(T[i, rs.index(neg(rs[j]))] == -T[j, rs.index(neg(rs[i]))] for i in range(40) for j in range(40))}" if k == 'neutral' else ''))
    kinds = sorted(set(TL[r].kind for r in rs))
    for ka in kinds:
        for kb in sorted(set(TL[c].kind for c in cols)):
            ent = [T[i, j] for i, a in enumerate(rs) for j, b in enumerate(cols) if TL[a].kind == ka and TL[b].kind == kb and T[i, j] != 0]
            if ent: say(f'      rows {ka} x columns {kb}: {len(ent)} entries, amounts on {sorted(set(str(x).lstrip("-")[0] for x in ent))}')
say('  (h: one of the ten; k: its opposite; m: a mover; each entry is +- one amount; the same amount in several entries is forced equal up to that sign)')

# the 5 x 10 table E (tens by five-bars) and the 5 x 5 up-type table U, and the relation between them
def E_table(eps, kind_ten, charge, colour, kind_five):
    tens = sorted([r for r in ROOTS if TL[r].kind == kind_ten and TL[r].charge == charge and ckey(r) == colour], key=lambda r: IDX[places(r)[0]])
    fives = sorted([neg(r) for r in ROOTS if TL[r].kind == kind_five and TL[r].charge == charge and ckey(r) == colour], key=lambda r: [IDX[p] for p in places(r)])
    E = sp.zeros(5, 10)
    for i, a in enumerate(tens):
        for j, b in enumerate(fives):
            if inner(a, b) == -1 and neg(add(a, b)) in L0.values(): E[i, j] = eps(a, b) * ALL[neg(add(a, b))]
    return E, tens, fives
def U_table(eps, colour):
    qs = sorted([r for r in ROOTS if TL[r].kind == 'Q' and TL[r].charge == Fr(2, 3) and ckey(r) == colour], key=lambda r: IDX[places(r)[0]])
    us = sorted([neg(r) for r in ROOTS if TL[r].kind == 'ubar(u)' and ckey(r) == colour], key=lambda r: IDX[places(r)[0]])
    U = sp.zeros(5, 5)
    for i, a in enumerate(qs):
        for j, b in enumerate(us):
            if inner(a, b) == -1 and neg(add(a, b)) in LB0.values(): U[i, j] = eps(a, b) * ALL[neg(add(a, b))]
    return U, qs, us
Ssum = sum(h ** 2 for h in H.values())
def pf4(A, idx):
    i, j, k, l = idx; return A[i, j] * A[k, l] - A[i, k] * A[j, l] + A[i, l] * A[j, k]
def relation(eps, flip=None):
    """Checks: E E^T = S - D A A^T D for the lepton and the down table, A the up-type table with the opposites' amounts set to s_P h_P."""
    sP = {p: (flip[L0[p]] * flip[LB0[p]] if flip else 1) for p in PAIRS}
    U, qs, us = U_table(eps, C1); Uh = U.subs({HB[p]: sP[p] * H[p] for p in PAIRS}, simultaneous=True)
    UU = (Uh * Uh.T).applyfunc(sp.expand)
    res = []
    for kt, ch, col, kf in (('e^c', Fr(1), C0, 'Lbar'), ('Q', Fr(-1, 3), C1, 'dbar')):
        E, tens, fives = E_table(eps, kt, ch, col, kf)
        G = (E * E.T).applyfunc(sp.expand)
        D = [1] + [1 if sp.expand(G[0, j] + UU[0, j]) == 0 else -1 for j in range(1, 5)]
        res.append(all(sp.expand(G[i, j] - (Ssum if i == j else 0) + D[i] * D[j] * UU[i, j]) == 0 for i in range(5) for j in range(5)))
    sg = lambda x: 1 if sp.expand(x).as_coeff_Mul()[0] > 0 else -1
    z = [1] + [-sg(Uh[0, j]) * sg(Uh[j, 0]) for j in range(1, 5)]          # z_i z_j = -sign(U_ij) sign(U_ji)
    antis = all(Uh[i, i] == 0 for i in range(5)) and all(sp.expand(Uh[i, j] ** 2 - Uh[j, i] ** 2) == 0 and z[i] * z[j] == -sg(Uh[i, j]) * sg(Uh[j, i]) for i in range(5) for j in range(5) if i != j)
    return res, antis, U, Uh
(resL, resD), antis, U0, Uh0 = relation(EPS0)
E0, tens0, fives0 = E_table(EPS0, 'e^c', Fr(1), C0, 'Lbar')
say('  the 5 x 10 lepton table E (rows e^c at 1..X; columns the charged doublet member on the ten pairs', [''.join(p) for p in PAIRS], '):')
for i in range(5): say('     ', [str(E0[i, j]) for j in range(10)])
say('  the 5 x 5 up-type table U (rows Q at 1..X, columns u^c at 1..X; amounts k on the opposites):')
for i in range(5): say('     ', [str(U0[i, j]) for j in range(5)])
say('  STRUCTURE: with S = sum of the ten squared amounts and A = U with every opposite carrying its root\'s amount (k_P = h_P):')
say('     E E^T = S - A A^T up to signs of the rows:  lepton', resL, ' down', resD, ';  A is antisymmetric up to signs of rows and columns:', antis)
Pq = sp.expand(sum(pf4(sp.Matrix(5, 5, lambda i, j: 0 if i == j else (1 if i < j else -1) * H[tuple(sorted((PN[i], PN[j]), key=IDX.get))]), [x for x in range(5) if x != k]) ** 2 for k in range(5)))
# x (x^2 - S x + P)^2 for U U^T ; (x - S)(x^2 - S x + P)^2 for E E^T ; P = sum over the five places of a squared Pfaffian
_PC = {}
def P_of(eps, flip=None):
    if id(eps) in _PC: return _PC[id(eps)]
    (rl, rd), an, U, Uh = relation(eps, flip)
    GU = (Uh * Uh.T).applyfunc(sp.expand)
    cpu = sp.Poly(GU.charpoly(lam).as_expr(), lam)
    cp = cpu.all_coeffs()        # x^5 - 2S x^4 + (S^2 + 2P) x^3 - 2 S P x^2 + P^2 x
    P = sp.expand((cp[2] - Ssum ** 2) / 2)
    okU = sp.expand(cpu.as_expr() - lam * (lam ** 2 - Ssum * lam + P) ** 2) == 0
    E, _, _ = E_table(eps, 'e^c', Fr(1), C0, 'Lbar')
    GE = (E * E.T).applyfunc(sp.expand)
    okE = sp.expand(GE.charpoly(lam).as_expr() - (lam - Ssum) * (lam ** 2 - Ssum * lam + P) ** 2) == 0
    _PC[id(eps)] = (rl, rd, an, P, okU, okE)
    return _PC[id(eps)]
rl, rd, an, P0, okU, okE = P_of(EPS0)
say('     mass^2 of the up type: x (x^2 - S x + P)^2 = 0:', okU, ';  of the lepton and down type: (x - S)(x^2 - S x + P)^2 = 0:', okE)
say('     P =', P0)
# P as a sum of five squared Pfaffians with signs on the amounts
sgn = None
for s in itertools.product((1, -1), repeat=9):
    sub_ = {H[p]: (s[i - 1] if i else 1) * H[p] for i, p in enumerate(PAIRS)}
    if sp.expand(Pq.subs(sub_, simultaneous=True) - P0) == 0: sgn = (1,) + s; break
say('     P = sum over the five places k of Pf_k^2, Pf_k the Pfaffian (h_ij h_lm - h_il h_jm + h_im h_jl) of the four other places, after the signs', dict(zip([''.join(p) for p in PAIRS], sgn)) if sgn else None, 'on the amounts:', sgn is not None)
say('     so with s1 >= s2 >= 0, s1^2 + s2^2 = S, s1 s2 = sqrt(P):   up type: s1, s1, s2, s2, 0;   lepton and down type: sqrt(s1^2 + s2^2), s1, s1, s2, s2;')
say('     on the same five tens, ten by ten:  (up)^2 + (down or lepton)^2 = S')

# ---- P1 ---------------------------------------------------------------------------------------------
v, vb, Mh, Mhb, a_, b_, c_, w_, wb = sp.symbols('v vbar M Mbar a b c w wbar')
say('\n=== 2. P1: an amount v on {4,X} only ===')
for k, rs in ROWS.items(): report(k, rs, {L0[('4', 'X')]: v})
say('  with the opposite carrying an amount too (vbar):')
for k, rs in ROWS.items(): report(k, rs, {L0[('4', 'X')]: v, LB0[('4', 'X')]: vb})

# ---- P2 ---------------------------------------------------------------------------------------------
say('\n=== 3. P2: v on {4,X}; a, b, c on {2,3}, {1,3}, {1,2}; the mover 4>X (M) and its opposite X>4 (Mbar) ===')
A2 = {L0[('4', 'X')]: v, L0[('2', '3')]: a_, L0[('1', '3')]: b_, L0[('1', '2')]: c_, MOV[('4', 'X')]: Mh, MOV[('X', '4')]: Mhb}
say('  what the mover 4>X pairs (rows x columns):')
for k in ('lepton (charge +1)',):
    T, cols = table(ROWS[k], {MOV[('4', 'X')]: Mh, MOV[('X', '4')]: Mhb})
    say('     ', [(nm(ROWS[k][i]), nm(cols[j]), str(T[i, j])) for i in range(T.rows) for j in range(T.cols) if T[i, j] != 0])
say('  <mover 4>X, neutral L on {4,X}> =', inner(MOV[('4', 'X')], L0[('4', 'X')]), ': the five-bar on {4,X} is not paired by it')
P2res = {}
for k, rs in ROWS.items(): P2res[k] = report(k, rs, A2, maxb=8)
say('  -> lepton and down: the three generations\' tens with the five-bars on {2,3}, {1,3}, {1,2} AND {4,X}: a 3 x 4 table [v 1 | (a, b, c)]: masses v, v, sqrt(v^2 + a^2 + b^2 + c^2); M does not enter: the correction through the left-overs is exactly nought')
# explicit Schur complement for the lepton sector
def schur(T, rows, cols, heavy_r, heavy_c):
    Lr = [i for i in range(T.rows) if i not in heavy_r]; Lc = [j for j in range(T.cols) if j not in heavy_c]
    Hi = T.extract(heavy_r, heavy_c).inv()
    eff = (T.extract(Lr, Lc) - T.extract(Lr, heavy_c) * Hi * T.extract(heavy_r, Lc)).applyfunc(sp.factor)
    return eff, Lr, Lc
def heavy_sets(rows):
    T, cols = table(rows, {MOV[('4', 'X')]: Mh, MOV[('X', '4')]: Mhb})
    return sorted({i for i in range(T.rows) for j in range(T.cols) if T[i, j] != 0}), sorted({j for i in range(T.rows) for j in range(T.cols) if T[i, j] != 0})
for k in ('lepton (charge +1)', 'down (charge -1/3, one colour)'):
    rs = ROWS[k]; T, cols = table(rs, A2); hr, hc = heavy_sets(rs)
    eff, Lr, Lc = schur(T, rs, cols, hr, hc)
    T0, _ = table(rs, A2); lightdirect = T0.extract(Lr, Lc)
    say(f'  {k}: heavy rows {[nm(rs[i]) for i in hr]}, heavy columns {[nm(cols[j]) for j in hc]}; det of the heavy block {sp.factor(T.extract(hr, hc).det())}')
    say(f'     Schur complement equals the direct light block (no correction at any order): {eff == lightdirect.applyfunc(sp.factor)}; light-heavy entries: {sum(1 for i in Lr for j in hc if T[i, j] != 0) + sum(1 for i in hr for j in Lc if T[i, j] != 0)}')
    nzr = [i for i in range(eff.rows) if any(eff[i, j] != 0 for j in range(eff.cols))]; nzc = [j for j in range(eff.cols) if any(eff[i, j] != 0 for i in range(eff.rows))]
    say(f'     light table, rows {[nm(rs[Lr[i]]) for i in nzr]} x columns {[nm(cols[Lc[j]]) for j in nzc]}: {eff.extract(nzr, nzc).tolist()}')
# P2 extended: the twelve movers between the generations' places and 4, X as small amounts
say('  --- extension: the twelve movers between 1, 2, 3 and 4, X as well (symbols mpq for p>q) ---')
A2x = dict(A2)
for k_ in '123':
    for o in '4X': A2x[MOV[(k_, o)]] = MS[(k_, o)]; A2x[MOV[(o, k_)]] = MS[(o, k_)]
EFFX = {}
for k in ('lepton (charge +1)', 'down (charge -1/3, one colour)'):
    rs = ROWS[k]; T, cols = table(rs, A2x); hr, hc = heavy_sets(rs)
    Lr = [i for i in range(T.rows) if i not in hr]; Lc = [j for j in range(T.cols) if j not in hc]
    lin = [T[i, j] for i in Lr for j in Lc if T[i, j] != 0 and T[i, j].free_symbols & set(MS.values())]
    hh = [T[i, j] for i in hr for j in hc if T[i, j] != 0 and T[i, j].free_symbols & set(MS.values())]
    eff, Lr, Lc = schur(T, rs, cols, hr, hc)
    EFFX[k] = (eff, [nm(rs[i]) for i in Lr], [nm(cols[j]) for j in Lc])
    say(f'  {k}: these movers enter the light block directly: {len(lin)}, the heavy block: {len(hh)}; so the correction is exactly of second order in them')
    rn, cn = EFFX[k][1], EFFX[k][2]
    gen_r = [i for i, n in enumerate(rn) if n in ('e1', 'e2', 'e3', 'Q1', 'Q2', 'Q3')]
    gen_c = [j for j, n in enumerate(cn) if n[:2] in ('L-', 'dc') and n[2:] in ('23', '13', '12', '4X')]
    gen_c = sorted(gen_c, key=lambda j: ['23', '13', '12', '4X'].index(cn[j][2:]))
    say(f'     effective table, rows {[rn[i] for i in gen_r]} x columns {[cn[j] for j in gen_c]}:')
    for i in gen_r: say('        ', [str(eff[i, j]) for j in gen_c])
    opp_c = [j for j, n in enumerate(cn) if j not in gen_c]
    say(f'     the same rows x the opposites\' columns {[cn[j] for j in opp_c]} (no entry before the movers):')
    for i in gen_r: say('        ', [str(eff[i, j]) for j in opp_c])
# numbers for the splitting at equal small movers: exact rational table, singular values as floats (a guide to sizes)
def svals(Mx):
    G = np.array((Mx * Mx.T).tolist(), dtype=float); return sorted(np.sqrt(np.abs(np.linalg.eigvalsh(G))), reverse=True)
effL, rnL, cnL = EFFX['lepton (charge +1)']
for vals in ({v: 1, a_: 0, b_: 0, c_: 0, Mh: 100, Mhb: 100}, {v: 1, a_: Fr(1, 2), b_: Fr(1, 3), c_: Fr(1, 5), Mh: 100, Mhb: 100}):
    sb = dict(vals); sb.update({MS[(k_, o)]: 1 for k_ in '123' for o in '4X'}); sb.update({MS[(o, k_)]: 1 for k_ in '123' for o in '4X'})
    X = effL.subs(sb); say(f'     guide (sizes only): {vals}, the twelve movers 1: singular values of the 7 x 7 light lepton table:', [round(float(x), 6) for x in svals(X)])

# ---- P3 ---------------------------------------------------------------------------------------------
say('\n=== 4. P3: equal sizes on all ten ===')
cnt = Counter()
for s in itertools.product((1, -1), repeat=10):
    cnt[int(P0.subs({H[p]: s[i] for i, p in enumerate(PAIRS)}))] += 1
say('  S = 10 always; P over the 1024 patterns of signs of the ten amounts:', dict(sorted(cnt.items())))
for Pv in sorted(cnt):
    s1 = sp.sqrt(sp.nsimplify((10 + sp.sqrt(100 - 4 * Pv)) / 2)); s2 = sp.sqrt(sp.nsimplify((10 - sp.sqrt(100 - 4 * Pv)) / 2))
    say(f'     P = {Pv} ({cnt[Pv]} patterns): s1^2, s2^2 = {sp.simplify(s1 ** 2)}, {sp.simplify(s2 ** 2)}; up type (s1, s1, s2, s2, 0), lepton and down (sqrt10, s1, s1, s2, s2); s1/s2 = {sp.nsimplify(sp.radsimp(sp.sqrt(sp.simplify(s1 ** 2 / s2 ** 2))))} = {float(s1 / s2):.6f}')
say('  the bracket\'s own all-plus pattern under the 16 choices of sign: P =', [int(P_of(e, f)[3].subs({h: 1 for h in H.values()})) for _, e, f in COCYCLES])
# which patterns treat the five places alike: all five Pfaffians of equal size
say('  patterns with the five places alike (the five |Pf_k| equal): P = 5 only (|Pf_k| = 1 each; |Pf_k| = 3 for all five would give P = 45 > S^2/4): then s1/s2 = 2 + sqrt5 = golden ratio cubed:', sp.simplify((2 + sp.sqrt(5)) - ((1 + sp.sqrt(5)) / 2) ** 3) == 0)
say('  the full sectors at one such pattern cannot be told from the count alone; equal sizes do not fix the spectrum: the signs (phases) of the amounts do')

# ---- P4 ---------------------------------------------------------------------------------------------
say('\n=== 5. P4: v on {4,X} and w on {1,2} ===')
A4 = {L0[('4', 'X')]: v, L0[('1', '2')]: w_}
for k, rs in ROWS.items(): report(k, rs, A4)
say('  with the opposites as well (vbar, wbar) and the mover 4>X, X>4 (M, Mbar):')
A4b = dict(A4); A4b.update({LB0[('4', 'X')]: vb, LB0[('1', '2')]: wb, MOV[('4', 'X')]: Mh, MOV[('X', '4')]: Mhb})
P4res = {}
for k, rs in ROWS.items(): P4res[k] = report(k, rs, A4b, maxb=4)

say('  two amounts on pairs that SHARE a place: v on {4,X} and u on {1,4} (they differ by the mover 1<->X):')
u_ = sp.Symbol('u')
report('lepton (charge +1)', ROWS['lepton (charge +1)'], {L0[('4', 'X')]: v, L0[('1', '4')]: u_})
say('  -> sharing a place: one root\'s amount turned by a mover: three tens at sqrt(v^2 + u^2), nothing else; disjoint pairs: two separate amounts, s1 and s2')
# ---- neutral sector ---------------------------------------------------------------------------------
say('\n=== 6. The neutral table (40 x 40, antisymmetric): what is light ===')
NR = ROWS['neutral']
def neutral_case(title, amounts, vals):
    T, cols = table(NR, amounts)
    Tn = T.subs(vals)
    rkT, K = frank(Tn, True)
    def rk(kind):
        idx = [i for i, r in enumerate(cols) if TL[r].kind == kind]
        if not K: return 0
        return frank(sp.Matrix([[kv[i] for kv in K] for i in idx]))
    pure = [nm(cols[i]) for i in range(40) if all(Tn[j, i] == 0 for j in range(40))]
    say(f'  {title}: rank {rkT}, without mass {len(K)}: of which doublet members L0: {rk("L")}, opposites Lb0: {rk("Lbar")}, movers: {rk("nu^c/singlet")}')
    say(f'      states that are wholly without mass: {pure}')
    return T, cols
gv = {v: 7, vb: 11, Mh: 101, Mhb: 103, a_: 2, b_: 3, c_: 5, w_: 13, wb: 17}
ab, bb, cb = sp.symbols('abar bbar cbar'); gv.update({ab: 19, bb: 23, cb: 29})
Lv = {L0[('4', 'X')]: v}; Lvv = {L0[('4', 'X')]: v, LB0[('4', 'X')]: vb}; MM = {MOV[('4', 'X')]: Mh, MOV[('X', '4')]: Mhb}
tri = {L0[('2', '3')]: a_, L0[('1', '3')]: b_, L0[('1', '2')]: c_}; trib = {LB0[('2', '3')]: ab, LB0[('1', '3')]: bb, LB0[('1', '2')]: cb}
neutral_case('v', Lv, gv)
neutral_case('v, vbar', Lvv, gv)
neutral_case('M, Mbar', MM, gv)
neutral_case('v, M, Mbar', {**Lv, **MM}, gv)
neutral_case('v, vbar, M, Mbar', {**Lvv, **MM}, gv)
neutral_case('v, vbar, M, Mbar, a, b, c', {**Lvv, **MM, **tri}, gv)
neutral_case('v, vbar, M, Mbar, a, b, c and abar, bbar, cbar', {**Lvv, **MM, **tri, **trib}, gv)
neutral_case('P4: v, w', A4, gv)
neutral_case('P4: v, w, vbar, wbar', {**A4, LB0[('4', 'X')]: vb, LB0[('1', '2')]: wb}, gv)
neutral_case('P4: v, w, vbar, wbar, M, Mbar', A4b, gv)
ub_ = sp.Symbol('ubar'); gv.update({u_: 31, ub_: 37})
neutral_case('sharing a place: v on {4,X}, u on {1,4}, and their opposites', {L0[('4', 'X')]: v, LB0[('4', 'X')]: vb, L0[('1', '4')]: u_, LB0[('1', '4')]: ub_}, gv)
neutral_case('the same with ubar/vbar = u/v (the opposite turned alike)', {L0[('4', 'X')]: v, LB0[('4', 'X')]: vb, L0[('1', '4')]: u_, LB0[('1', '4')]: ub_}, {**gv, v: 7, vb: 14, u_: 3, ub_: 6})
neutral_case('all ten, all opposites (generic), no mover', {**{L0[p]: H[p] for p in PAIRS}, **{LB0[p]: HB[p] for p in PAIRS}}, GEN)
neutral_case('all ten, all opposites, all movers (generic)', ALL, GEN)
say('  blocks for v, vbar, M, Mbar:'); report('neutral', NR, {**Lvv, **MM}, maxb=8)
say('  blocks for v, vbar, M, Mbar and abar, bbar, cbar (the opposites on the triangle; these reach the three neutrinos):')
Tn_, cn_, outn = report('neutral', NR, {**Lvv, **MM, **trib}, maxb=10)
say('  see-saw form: v, vbar and ONLY the opposite mover X>4 (Mbar), not 4>X:')
report('neutral', NR, {**Lvv, MOV[('X', '4')]: Mhb}, maxb=4)
mu = sp.Symbol('mu')
ins = {MOV[(p_, q_)]: mu for p_ in '123' for q_ in '123' if p_ != q_}
say('  the three neutrinos with abar, bbar, cbar and the six movers inside 1, 2, 3 (one amount mu on each):')
Tss, css, oss = report('neutral', NR, {**trib, **ins}, maxb=3)
for vals in ({ab: 1, bb: 1, cb: 1, mu: 100}, {ab: 1, bb: 2, cb: 3, mu: 100}, {ab: 1, bb: 1, cb: 1, mu: 0}):
    X = Tss.subs(vals); G = np.array((X * X.T).tolist(), dtype=float)
    sv_ = sorted(np.sqrt(np.abs(np.linalg.eigvalsh(G))), reverse=True)
    say(f'     guide (sizes only) {vals}: nonzero singular values:', [round(float(x), 5) for x in sv_ if x > 1e-9], ' rank', frank(X))
# see-saw: the three neutrinos L0 on the triangle against the movers inside 1,2,3
say('  joins of the three neutrinos (L0 on {2,3},{1,3},{1,2}) with a mover through an amount on an opposite:')
for p in (('2', '3'), ('1', '3'), ('1', '2')):
    js = [(nm(m), ''.join(q)) for m in MOV.values() for q in PAIRS if add(add(L0[p], m), LB0[q]) == ZERO]
    say(f'     L0{"".join(p)}: (mover, pair of the opposite carrying the amount): {js}')
say('  joins of two movers through a third (a Majorana-type entry mover x mover needs an amount on a mover):', sum(1 for x in MOV.values() for y in MOV.values() if inner(x, y) == -1), 'ordered pairs; through the mover 4>X or X>4:',
    [(nm(x), nm(y)) for x in MOV.values() for y in MOV.values() if inner(x, y) == -1 and neg(add(x, y)) in (MOV[('4', 'X')], MOV[('X', '4')])])
say('  entries L0 x L0 and Lb0 x Lb0 in the complete table: none:', all(TL[neg(add(x, y))].kind not in ('L', 'Lbar', 'nu^c/singlet') or True for x in L0.values() for y in L0.values() if inner(x, y) == -1) and
    not any(inner(x, y) == -1 and neg(add(x, y)) in ALL for x in L0.values() for y in L0.values()))
# the direction that carries the amount and its three partners, when two carry one
say('  roles: for an amount on one root the charged-lepton partners (rows e^c x columns L-) are:')
for nm_, am in (('v on {4,X}', {L0[('4', 'X')]: v}), ('w on {1,2}', {L0[('1', '2')]: w_}), ('both', A4)):
    T, cols = table(ROWS['lepton (charge +1)'], am)
    say(f'     {nm_}:', [(nm(ROWS['lepton (charge +1)'][i]), nm(cols[j]), str(T[i, j])) for i in range(T.rows) for j in range(T.cols) if T[i, j] != 0])

# ---- item 5: the five chi; an amount on b ------------------------------------------------------------
say('\n=== 7. In terms of the five chi; an amount y on b = -(chi_1 + ... + chi_X) ===')
say('  diagonal of E E^T: (E E^T)_kk = sum of h_P^2 over the roots P that meet chi_k:', all(sp.expand((E0 * E0.T)[i, i] - sum(H[p] ** 2 for p in PAIRS if inner(L0[p], CHI[PN[i]]) != 0)) == 0 for i in range(5)))
say('  off the diagonal: (E E^T)_kl = +- sum over m of h_km h_lm: products of amounts on two roots that share a place (they differ by the mover k<->l):',
    all(sp.expand((E0 * E0.T)[i, j] ** 2 - sum(H[tuple(sorted((PN[i], m), key=IDX.get))] * H[tuple(sorted((PN[j], m), key=IDX.get))] * s for m, s in zip([m for m in PN if m not in (PN[i], PN[j])], sg)) ** 2) == 0
        for i in range(5) for j in range(5) if i != j for sg in [next(sg for sg in itertools.product((1, -1), repeat=3) if sp.expand((E0 * E0.T)[i, j] ** 2 - sum(H[tuple(sorted((PN[i], m), key=IDX.get))] * H[tuple(sorted((PN[j], m), key=IDX.get))] * s for m, s in zip([m for m in PN if m not in (PN[i], PN[j])], sg)) ** 2) == 0)]))
say('  a ten at k and a five-bar on {i,j} are joined by the root on {l,m} iff chi_k is the one chi that both the five-bar and that root meet (k is on neither pair)')
yb = sp.Symbol('y')
say('  y alone: every root is tied to its own opposite with |<root, b>| y = (number of the five it meets, the chi themselves 6) y:')
for k, rs in ROWS.items():
    T, cols = table(rs, {}, yb=yb)
    say(f'     {k}:', dict(Counter((TL[rs[i]].kind, str(sp.Abs(T[i, i] / yb))) for i in range(T.rows))), ' off the diagonal:', sum(1 for i in range(T.rows) for j in range(T.cols) if i != j and T[i, j] != 0))
say('  y with v (v on {4,X}; vbar on the opposite for the up type): the generation k block (rows: ten, opposite five-bar; columns: opposite ten, five-bar):')
for k, kinds in (('lepton (charge +1)', ('e1', 'Lb+23')), ('down (charge -1/3, one colour)', ('Q1', 'db23'))):
    rs = ROWS[k]; T, cols = table(rs, {L0[('4', 'X')]: v}, yb=yb)
    idx = [i for i, r in enumerate(rs) if nm(r) in kinds]; B = T.extract(idx, idx)
    say(f'     {k}: rows {[nm(rs[i]) for i in idx]}, columns {[nm(cols[i]) for i in idx]}: {B.tolist()}; mass^2: {svpoly(B)} = 0; product of the two masses = {sp.factor(B.det())} (the two meeting numbers times y^2); for y << v the light one is (product)/v')
# first order in y of the generation's own term after the left-overs are taken out (as run 1959 E3)
def y_first_order(k, amounts, pick_r, pick_c):
    rs = ROWS[k]; T, cols = table(rs, amounts, yb=yb); hr, hc = heavy_sets(rs)
    Lr = [i for i in range(T.rows) if i not in hr]; Lc = [j for j in range(T.cols) if j not in hc]
    T0 = T.subs(yb, 0); dT = T.diff(yb)
    Hi = T0.extract(hr, hc).inv()
    # d/dy [T_LL - T_LH H^-1 T_HL] at y = 0 = dT_LL + T_LH H^-1 dH H^-1 T_HL  (dT_LH = dT_HL = 0: y ties a state only to its own opposite)
    d = dT.extract(Lr, Lc) + T0.extract(Lr, hc) * Hi * dT.extract(hr, hc) * Hi * T0.extract(hr, Lc)
    z = T0.extract(Lr, Lc) - T0.extract(Lr, hc) * Hi * T0.extract(hr, Lc)
    ri = [i for i, x in enumerate(Lr) if nm(rs[x]) == pick_r][0]; ci = [j for j, x in enumerate(Lc) if nm(cols[x]) == pick_c][0]
    return sp.factor(z[ri, ci]), sp.factor(d[ri, ci])
A5 = {L0[('4', 'X')]: v, LB0[('4', 'X')]: vb, MOV[('4', 'X')]: Mh, MOV[('X', '4')]: Mhb}
for k_ in '123':
    for o in '4X': A5[MOV[(k_, o)]] = MS[(k_, o)]; A5[MOV[(o, k_)]] = MS[(o, k_)]
for k, pr, pc, what in (('up (charge +2/3, one colour)', 'Q1', 'uc1', 'Q_1 with u^c_1'), ('down (charge -1/3, one colour)', 'Q1', 'dc23', 'Q_1 with d^c on {2,3}'), ('lepton (charge +1)', 'e1', 'L-23', 'e^c_1 with L on {2,3}')):
    z, d = y_first_order(k, A5, pr, pc)
    say(f'     {what}: at y = 0: {z};  coefficient of y at first order: {d}')
q1 = [r for r in ROWS['up (charge +2/3, one colour)'] if nm(r) == 'Q1'][0]; u1 = [neg(r) for r in ROWS['up (charge +2/3, one colour)'] if nm(r) == 'ub1'][0]
say('  products with (chi_1, .., chi_X): Q_1', [inner(q1, CHI[k]) for k in PN], ' u^c_1', [inner(u1, CHI[k]) for k in PN], ': between them they meet each of the five once; 5 = 1 + 4')
say('  <b, .> on the kinds: Q', sorted(set(inner(r, BVEC) for r in ROWS['up (charge +2/3, one colour)'] if TL[r].kind == 'Q')), ' u^c', sorted(set(inner(r, BVEC) for r in ROOTS if TL[r].kind == 'u^c')),
    ' d^c', sorted(set(inner(r, BVEC) for r in ROOTS if TL[r].kind == 'd^c')), ' L', sorted(set(inner(r, BVEC) for r in ROOTS if TL[r].kind == 'L')), ' e^c', sorted(set(inner(r, BVEC) for r in ROOTS if TL[r].kind == 'e^c')))

# ---- item 3: natural choices, a GUIDE ---------------------------------------------------------------
say('\n=== 8. GUIDE only (not a result, nothing fitted): natural choices and Koide\'s form ===')
def koide(ms):
    ms = [float(m) for m in ms]; return sum(ms) / sum(math.sqrt(m) for m in ms) ** 2
def koide_delta(ms):
    r = sorted(math.sqrt(float(m)) for m in ms); mean = sum(r) / 3
    amp = math.sqrt(sum((x - mean) ** 2 for x in r) * 2 / 3) / mean      # sqrt m_k = mean (1 + amp cos(delta + 2 pi k/3))
    cosd = (r[2] / mean - 1) / amp if amp > 0 else 1
    return amp, math.acos(max(-1, min(1, cosd)))
say('  measured (guide, from memory): e, mu, tau: Q = 2/3 to 1e-5, amplitude sqrt2, delta = 0.2222 = 2/9')
say('  (a) the three generations (v, v, sqrt(v^2 + r^2)), r^2 = a^2 + b^2 + c^2: two equal masses; in Koide\'s form two equal means delta = 0 (or pi/3), never 2/9:')
for rr in (0, 1, 3, 10, 30, 67.94, 100):
    ms = [1, 1, math.sqrt(1 + rr * rr)]; amp, dl = koide_delta(ms); say(f'      r/v = {rr}: Q = {koide(ms):.5f}, amplitude {amp:.4f}, delta = {dl:.4f}')
say('      Q = 2/3 exactly at sqrt(1 + r^2/v^2) = 2 (3 + 2 sqrt2)^2 = 34 + 24 sqrt2 = 67.94; equal a = b = c (the turn of three\'s set) is a circulant with a real entry: the same two-equal shape')
say('  (b) one mass of each size from the five tens, (s2, s1, sqrt(s1^2 + s2^2)):')
for t in (0.001, 0.01, 0.1, 0.236068, 0.5, 1):
    ms = [t, 1, math.sqrt(1 + t * t)]; amp, dl = koide_delta(ms); say(f'      s2/s1 = {t}: Q = {koide(ms):.5f}, amplitude {amp:.4f}, delta = {dl:.4f}')
say('      Q stays below 1/2: never 2/3')
p_, q_ = sp.symbols('p q', positive=True)
neighbour = lambda p: (IDX[p[0]] - IDX[p[1]]) % 5 in (1, 4)
say('  (c) the tick\'s 5 + 5: p on the five neighbour pairs, q on the five others, with signs: (S, P) classes:')
cl = Counter()
for s in itertools.product((1, -1), repeat=10):
    cl[sp.factor(P0.subs({H[pp]: s[i] * (p_ if neighbour(pp) else q_) for i, pp in enumerate(PAIRS)}, simultaneous=True))] += 1
for kx, n in sorted(cl.items(), key=lambda t: -t[1]): say(f'      P = {kx}  ({n} patterns); S = 5 p^2 + 5 q^2')
say('  (d) amounts in proportion to the signed day counts of CRY-1622 (7) (e: -3, -3, +3; d: 5, -1, -1) on the triangle: sizes equal for e (as (a) with r^2 = 3 a^2), 5:1:1 for d (r^2 = 27): still two equal')
say('  (e) the second-order terms through the twelve movers (section 3) are not circulant for general movers; for the twelve equal see the numbers in section 3')

# ---- hostile check ----------------------------------------------------------------------------------
say('\n=== 9. Hostile check ===')
okc = []
for name, eps, fl in COCYCLES:
    rl, rd, an, P, okU_, okE_ = P_of(eps, fl)
    # P2 under this cocycle: the light lepton block
    T, cols = table(ROWS['lepton (charge +1)'], A2, eps); bl = blocks(T)
    polys = sorted(str(svpoly(T.extract(r_, c_))) for r_, c_ in bl if r_ and c_)
    Tn, _ = table(NR, {**Lvv, **MM}, eps); nrk = frank(Tn.subs(gv))
    Tg, _ = table(NR, ALL, eps); grk = frank(Tg.subs(GEN))
    cntP = Counter(int(P.subs({H[p]: s[i] for i, p in enumerate(PAIRS)})) for s in itertools.product((1, -1), repeat=10)) if name in ('standard',) or 'any' in name else None
    okc.append((name, rl, rd, an, okU_, okE_, polys, nrk, grk, cntP))
ref = okc[0]
say('  16 choices of the bracket\'s sign (8 orders of the simple roots; 4 with rephasings even under a -> -a; 4 with any rephasing):')
say('     E E^T = S - A A^T (lepton, down):', all(x[1] and x[2] for x in okc), '; A antisymmetric up to signs:', all(x[3] for x in okc), '; the two factorisations:', all(x[4] and x[5] for x in okc))
say('     P2\'s blocks (mass^2 polynomials) identical:', all(x[6] == ref[6] for x in okc), '; neutral rank (v, vbar, M, Mbar):', sorted(set(x[7] for x in okc)), '; generic neutral rank:', sorted(set(x[8] for x in okc)))
say('     classes of P at equal sizes identical where recomputed:', all(x[9] == ref[9] for x in okc if x[9] is not None), ref[9])
# the old dictionary: do the kinds agree root by root
km = Counter((TL[r].kind, OLD[r].kind) for r in ROOTS)
say('  the old dictionary (through run 1937\'s element): kinds root by root (tick\'s frame, old):', len(km), 'pairs for', len(set(k for k, _ in km)), 'kinds;', dict(sorted((f'{a_}~{b}', n) for (a_, b), n in km.items())))
say('  the ten in the old dictionary\'s names (pair: kind, copy):', {''.join(p): f'{OLD[L0[p]].kind} {OLD[L0[p]].generation}' for p in PAIRS})
say('  the tables are statements about roots and the bracket; the old dictionary only renames the states (four of the ten are its neutrinos, six its Higgs-type roots), so nothing in 1 to 7 changes with it')
# gauge roots as states
say('  if the gauge roots are counted as states in the same tables (the W root in the lepton table, the X roots in the down table):')
for k, (ch, col) in SECT.items():
    rs = sector_rows(ch, col, gauge=True)
    if len(rs) == len(ROWS[k]): continue
    say(f'     {k}: {len(rs)} states, added {[nm(r) for r in rs if cls(r) == "gauge"]}')
    report(k + ' with gauge roots, P2 amounts and vbar', rs, {**A2, LB0[('4', 'X')]: vb}, maxb=8)
say('  the tick: the tables use the bracket and the labels only; no tick enters, so no order of the tick enters, except through the tick\'s-frame labels themselves and in 8 (c)')
say('  hands: every table here is between two hands (rows one, columns the other); for one left-handed multiplet every entry cancels against its transpose (CRY-1186); the neutral table is antisymmetric, so there it is plain: x^T T x = 0')
open(os.path.join(HERE, 'out.txt'), 'w').write('\n'.join(LOG) + '\n')
