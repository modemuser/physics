"""Run 1959: the up-type join (ten, ten, five) on the five places. Exact (integers, Fractions, sympy). Tick's-frame labels unless
said; setup reused from run 1956. Writes only into this folder."""
import sys, os, json, itertools, random
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
from fractions import Fraction as Fr
from collections import Counter, defaultdict, deque
import numpy as np
import sympy as sp
from physics import e8, tick, labels
from physics.e8 import ROOTS, INDEX, CARTAN, act, neg, inner, THETA, S as REFL

LOG = []; OUT = {}
def say(*a):
    s = ' '.join(str(x) for x in a); print(s); LOG.append(s); sys.stdout.flush()
def add(a, b): return tuple(x + y for x, y in zip(a, b))
def sub(a, b): return tuple(x - y for x, y in zip(a, b))
ZERO = (0,) * 8
def ginv(g):
    Ci = np.array(e8.exact_inverse(CARTAN.tolist()), dtype=object)
    M = Ci.dot(g.T.astype(object)).dot(CARTAN.astype(object))
    return np.array([[int(x) for x in row] for row in M], dtype=np.int64)

gN = np.array(json.load(open(os.path.join(ROOT, 'sims/run1937/results.json')))['gN_matrix'], dtype=np.int64); gNi = ginv(gN)
TL = {r: labels.tick_frame_label(r) for r in ROOTS}
OL = {r: labels.old_label(r) for r in ROOTS}
OLD = {r: OL[act(gN, r)] for r in ROOTS}
W = tick.tick_matrix(); Pt = gNi @ tick.turn_of_three() @ gN
WP = [np.linalg.matrix_power(W, t) for t in range(30)]
ORB = {r: [act(WP[t], r) for t in range(30)] for r in ROOTS}
def dots(r, th=THETA): return tuple(inner(x, th) for x in ORB[r])
def meet(a, b): return tuple(inner(x, b) for x in ORB[a])
PN = ['1', '2', '3', '4', 'X']; IDX = {n: i for i, n in enumerate(PN)}
def places(r):
    tl = TL[r].generation
    if tl is None: return ()
    if tl[0] == '1': return (PN[tl[1]],)
    if tl[0] == '2': return tuple(sorted(PN[i] for i in tl[1]))
    return (PN[tl[1]], PN[tl[2]])                       # mover p>q: +1 at p, -1 at q
def pstr(r):
    tl = TL[r].generation
    if tl is None: return '-'
    if tl[0] == 'r': return PN[tl[1]] + '>' + PN[tl[2]]
    return '{' + ','.join(places(r)) + '}'
def neigh(pp):
    a, b = [IDX[x] for x in pp]; return (a - b) % 5 in (1, 4)
def sym(seq): return ''.join('+' if v == 1 else '-' if v == -1 else '.' if v == 0 else str(abs(v)) for v in seq)
TEN = ('Q', 'u^c', 'e^c', 'Qbar', 'ubar(u)', 'ebar'); FIVE = ('d^c', 'L', 'dbar', 'Lbar')
def cls(r):
    k = TL[r].kind
    return 'ten' if k in TEN else 'five' if k in FIVE else 'mover' if k == 'nu^c/singlet' else 'gauge'
MOV = {places(r): r for r in ROOTS if cls(r) == 'mover'}                    # (p, q) -> mover p>q
PAIRS = [tuple(c) for c in itertools.combinations(PN, 2)]
ps = lambda p: '{' + ','.join(p) + '}'
L0 = {places(r): r for r in ROOTS if TL[r].kind == 'L' and TL[r].charge == 0}          # the ten neutral doublet members
LB0 = {p: neg(r) for p, r in L0.items()}                                                # their opposites (kind Lbar, charge 0)
assert all(TL[r].kind == 'Lbar' and TL[r].charge == 0 for r in LB0.values())
QU = [r for r in ROOTS if TL[r].kind == 'Q' and TL[r].charge == Fr(2, 3)]
QD = [r for r in ROOTS if TL[r].kind == 'Q' and TL[r].charge == Fr(-1, 3)]
UC = [r for r in ROOTS if TL[r].kind == 'u^c']
# colour index: pair Q with its u^c of the anticolour by the fact that a join exists
def colkey(r): return tuple(labels._y(r, labels.CS5)[:3])
COLS = sorted(set(colkey(r) for r in QU)); assert len(COLS) == 3

# ===================================================================================================
say('=== A. P1: every up-type join; is any diagonal ===')
up = []          # (Q(2/3), u^c, h)
for a in QU:
    for b in UC:
        if inner(a, b) == -1:
            h = neg(add(a, b)); up.append((a, b, h))
upc = []         # (Q(-1/3), u^c, h): the charged member
for a in QD:
    for b in UC:
        if inner(a, b) == -1: upc.append((a, b, neg(add(a, b))))
say('joins Q(2/3) + u^c + h = 0:', len(up), ' kinds of h:', dict(Counter((TL[h].kind, str(TL[h].charge)) for a, b, h in up)))
say('joins Q(-1/3) + u^c + h = 0:', len(upc), ' kinds of h:', dict(Counter((TL[h].kind, str(TL[h].charge)) for a, b, h in upc)))
diag = [(a, b, h) for a, b, h in up + upc if places(a) == places(b)]
say('P1 joins with Q and u^c at the SAME place:', len(diag))
say('P1 product <Q_p, u^c_q> by (same place, same colour pairing): ', dict(Counter((places(a) == places(b), inner(a, b)) for a in QU for b in UC)))
say('P1 is Q_k + u^c_k ever the opposite of a root (any k, any colours):', any(neg(add(a, b)) in INDEX for a in QU + QD for b in UC if places(a) == places(b)),
    '; <Q_k, u^c_k> values:', sorted(set(inner(a, b) for a in QU + QD for b in UC if places(a) == places(b))))
say('P1 the joiner sits on the pair of the two tens (all 120):', all(set(places(h)) == set(places(a)) | set(places(b)) for a, b, h in up + upc))
# is the joiner the same root for (Q_i, u^c_j) and (Q_j, u^c_i), and for the three colours
jr = defaultdict(set)
for a, b, h in up: jr[frozenset(places(a) + places(b))].add(h)
say('P1/P3 one joining root per pair of places, whatever the order (Q_i u^c_j or Q_j u^c_i) and the colour:', all(len(v) == 1 for v in jr.values()),
    '; it is the opposite of the neutral L on that pair (kind Lbar, charge 0):', all(list(v)[0] == LB0[tuple(sorted(k, key=IDX.get))] for k, v in jr.items()))
OUT['P1'] = dict(joins_neutral=len(up), joins_charged=len(upc), diagonal=len(diag))

# ===================================================================================================
say('\n=== B. P2: the joining root for the three generations ===')
GEN = {'1': ('2', '3'), '2': ('1', '3'), '3': ('1', '2')}
say('assignment of CRY-1622: generation k = ten at k with the five-bar on', GEN, '; its neutrino is the neutral L on that pair')
say('pair | joins Q_i u^c_j | root (simple-root coefficients) | kind, colour, T3, Y, charge | day sum f | (E, Q) | bits over the day | name through the older dictionary | neighbours on the ring')
rowsB = []
for p in PAIRS:
    h = LB0[p]; nu = L0[p]
    k = [g for g, v in GEN.items() if v == p]
    row = dict(pair=ps(p), root=list(h), kind=TL[h].kind, colour=TL[h].colour, T3=str(TL[h].T3), Y=str(TL[h].Y), charge=str(TL[h].charge), f=tick.day_sum(h), counts=tick.counts(h),
               bits=sym(dots(h)), older=f'{OLD[h].kind} {OLD[h].generation}', is_opposite_of_neutrino_of_generation=k[0] if k else None, neighbours=neigh(p),
               nu_root=list(nu), nu_f=tick.day_sum(nu), nu_counts=tick.counts(nu), nu_bits=sym(dots(nu)), nu_older=f'{OLD[nu].kind} {OLD[nu].generation}')
    rowsB.append(row)
    say(f"  {row['pair']:6s} Q_{p[0]} u^c_{p[1]}, Q_{p[1]} u^c_{p[0]} | {h} | {row['kind']} {row['colour']} T3={row['T3']} Y={row['Y']} q={row['charge']} | f={row['f']} | {row['counts']} | {row['bits']} | {row['older']} | {'n' if row['neighbours'] else 'x'}"
        + (f"  = opposite of the neutrino of generation {k[0]}" if k else ''))
say('the neutrinos themselves (neutral L on the pair): pair | root | f | (E, Q) | bits | older name')
for row in rowsB: say(f"  {row['pair']:6s} {tuple(row['nu_root'])} f={row['nu_f']} {row['nu_counts']} {row['nu_bits']} {row['nu_older']}")
say('P2 for i, j in {1,2,3}: the joiner of Q_i u^c_j is the opposite of the neutrino of the third generation k (not a different Higgs-type partner):',
    all(LB0[GEN[k]] == neg(L0[GEN[k]]) and all(h == LB0[GEN[k]] for a, b, h in up if set(places(a) + places(b)) == set(GEN[k])) for k in GEN))
say('P2 the charged member of the same doublet joins Q(-1/3)_i with u^c_j: kind/charge', dict(Counter((TL[h].kind, str(TL[h].charge)) for a, b, h in upc)),
    '; it differs from the neutral one by a W root:', all(TL[sub(h, LB0[tuple(sorted(places(h), key=IDX.get))])].kind == 'W' for a, b, h in upc))
OUT['P2'] = rowsB

# ===================================================================================================
say('\n=== C. Item 5: the complete list of up-type joins ===')
tab = defaultdict(int)
for a, b, h in up: tab[(places(a)[0], places(b)[0])] += 1
say('number of joins Q(2/3) at row place, u^c at column place (three colours each); the joiner is the opposite of the neutral L on {row, column}:')
say('        ' + '  '.join(f'u^c@{q}' for q in PN))
for p in PN: say(f'  Q@{p}   ' + '  '.join(f'{tab[(p, q)]:5d}' for q in PN))
percol = Counter((places(a)[0], places(b)[0], colkey(a)) for a, b, h in up)
say('each (row, column, colour of Q) exactly once:', set(percol.values()) == {1}, len(percol), '; the u^c has the anticolour: <colour weights> sum to nought:',
    all(tuple(x + y for x, y in zip(colkey(a), colkey(b))) == tuple([sum(colkey(a)) / 3 + sum(colkey(b)) / 3] * 3) for a, b, h in up))
perh = Counter(tuple(sorted(places(h), key=IDX.get)) for a, b, h in up)
say('per joining root (one per pair of places): joins', dict((ps(k), v) for k, v in perh.items()), ' = 2 orders x 3 colours')
say('the neutral L roots themselves (not their opposites) join no Q with u^c:', not any(TL[h].kind == 'L' for a, b, h in up + upc),
    '; they join the opposites (Qbar with ubar):', sum(1 for a in ROOTS if TL[a].kind == 'Qbar' for b in ROOTS if TL[b].kind == 'ubar(u)' and inner(a, b) == -1 and TL[neg(add(a, b))].kind == 'L'))

# ===================================================================================================
say('\n=== D. P3: the signs of the bracket and the 3 x 3 table ===')
ADJ = [(i, j) for i in range(8) for j in range(8) if i != j and CARTAN[i][j] == -1]
def make_eps(rank_of_node, flip=None):
    """Frenkel-Kac sign: bimultiplicative, eps(a_i, a_i) = -1, eps(a_i, a_j) = -1 for adjacent i before j in the given order, +1 otherwise.
    flip: optional dict root -> +-1, a rephasing e_a -> flip[a] e_a of the root vectors."""
    first = [(i, j) for (i, j) in ADJ if rank_of_node[i] < rank_of_node[j]]
    def eps(a, b):
        n = sum(a[i] * b[i] for i in range(8)) + sum(a[i] * b[j] for i, j in first)
        s = -1 if n % 2 else 1
        if flip is not None:
            c = add(a, b)
            s *= flip[a] * flip[b] * (flip[c] if c in flip else 1)
        return s
    return eps
EPS0 = make_eps(list(range(8)))
# checks of the cocycle on the roots
okA = all(EPS0(a, b) * EPS0(b, a) == (-1) ** (inner(a, b) % 2) for a in ROOTS[:60] for b in ROOTS)
okB = all(EPS0(a, a) == -1 for a in ROOTS)
trip = [(a, b, neg(add(a, b))) for a in ROOTS for b in ROOTS if inner(a, b) == -1]
okC = all(EPS0(a, b) == EPS0(b, c) == EPS0(c, a) == -EPS0(b, a) for a, b, c in trip)
random.seed(1959)
def jac(eps, n=3000):
    bad = 0
    for _ in range(n):
        a, b, c = random.sample(ROOTS, 3)
        if neg(a) in (b, c) or neg(b) == c: continue          # terms through the Cartan part are not in this check
        tot = defaultdict(int)
        for x, y, z in ((a, b, c), (b, c, a), (c, a, b)):
            xy = add(x, y)
            if xy in INDEX and add(xy, z) in INDEX: tot[add(xy, z)] += eps(x, y) * eps(xy, z)
        bad += any(v != 0 for v in tot.values())
    return bad
say('cocycle: eps(a,b) eps(b,a) = (-1)^<a,b>:', okA, '; eps(a,a) = -1:', okB, '; on all', len(trip), 'ordered closed triples eps(a,b) = eps(b,c) = eps(c,a) = -eps(b,a):', okC,
    '; Jacobi failures on 3000 random triples (root-to-root terms):', jac(EPS0))
say('so T(a, b, c) = eps(a, b) for a + b + c = 0 is totally antisymmetric (the bracket [e_a, e_b] = eps(a, b) e_(a+b); built from the ordered bilinear form on the simple roots)')

def qu(p, c): return [r for r in QU if places(r) == (p,) and colkey(r) == c][0]
def ucj(a, q):
    v = [b for b in UC if places(b) == (q,) and inner(a, b) == -1]
    assert len(v) == 1; return v[0]
def up_sign_table(eps, c, pl=PN):
    """M[p][q] = eps(Q_p, u^c_q) (colour c), 0 on the diagonal."""
    return [[0 if p == q else eps(qu(p, c), ucj(qu(p, c), q)) for q in pl] for p in pl]
def cyc_inv(Ms, pl=PN):
    out = {}
    for t in itertools.combinations(range(len(pl)), 3):
        i, j, k = t
        out[''.join(pl[x] for x in t)] = Fr(Ms[i][j] * Ms[j][k] * Ms[k][i], Ms[i][k] * Ms[k][j] * Ms[j][i])
    return out
for c in COLS:
    Ms = up_sign_table(EPS0, c)
    say('colour', [str(x) for x in c], 'signs eps(Q_p, u^c_q), rows p, columns q (1,2,3,4,X):', Ms, ' raw: symmetric', all(Ms[i][j] == Ms[j][i] for i in range(5) for j in range(5)),
        'antisymmetric', all(Ms[i][j] == -Ms[j][i] for i in range(5) for j in range(5)))
    ci = cyc_inv(Ms)
    say('   cycle invariant M_pq M_qr M_rp / (M_pr M_rq M_qp) on the ten triples of places:', {k: str(v) for k, v in ci.items()})
INV0 = [set(cyc_inv(up_sign_table(EPS0, c)).values()) for c in COLS]
say('P3 the only number a rephasing of the root vectors cannot change, the cycle invariant, is -1 on all ten triples, all colours:', all(s == {Fr(-1)} for s in INV0))
a_, b_, c_ = sp.symbols('a b c', positive=True)       # amounts on {2,3}, {1,3}, {1,2}: opposite the neutrinos of generations 1, 2, 3
AM = {frozenset('23'): a_, frozenset('13'): b_, frozenset('12'): c_}
lam = sp.symbols('lambda')
def table3(eps, c):
    Ms = up_sign_table(eps, c, ['1', '2', '3'])
    return sp.Matrix(3, 3, lambda i, j: 0 if i == j else Ms[i][j] * AM[frozenset(PN[i] + PN[j])])
M3 = table3(EPS0, COLS[0])
say('the table on generations 1, 2, 3 (rows Q_i, columns u^c_j; a on {2,3}, b on {1,3}, c on {1,2}):', M3.tolist())
say('   det =', sp.factor(M3.det()), '; char. polynomial of M M^T:', sp.factor((M3 * M3.T).charpoly(lam).as_expr()))
ns = M3.nullspace()[0]; nsT = M3.T.nullspace()[0]
say('   the up-type state with no mass: Q-side', (M3.T.nullspace()[0] * sp.lcm([sp.denom(x) for x in nsT])).T.tolist(), ' u^c-side', (ns * sp.lcm([sp.denom(x) for x in ns])).T.tolist(),
    ' -> its shares on generations 1, 2, 3: a^2, b^2, c^2 over a^2 + b^2 + c^2')
Msym = sp.Matrix([[0, c_, b_], [c_, 0, a_], [b_, a_, 0]])
say('for comparison, the SYMMETRIC zero-diagonal table (not what the bracket gives): char. polynomial of M:', sp.factor(Msym.charpoly(lam).as_expr()), '; equal amounts:',
    sorted(Msym.subs({a_: 1, b_: 1, c_: 1}).eigenvals().items()), '; det =', sp.factor(Msym.det()))
big = sp.symbols('A', positive=True)
say('   symmetric, a = 100, b = c = 1: roots of x^3 - (a^2 + 2) x - 2a:', [sp.re(x).evalf(10) for x in sp.Poly(lam ** 3 - 10002 * lam - 200, lam).nroots(n=12)], ' (about a + 1/a, -a + 1/a, -2bc/a; they add to nought)')
gen = sp.Matrix([[0, sp.Integer(100), 1], [1, 0, 1], [1, 1, 0]])
sv = sorted([sp.sqrt(sp.re(x)).evalf(8) for x in sp.Poly((gen * gen.T).charpoly(lam).as_expr(), lam).nroots(n=15)], reverse=True)
say('guide: a zero-diagonal table with SIX independent entries, one large ([[0,100,1],[1,0,1],[1,1,0]]): singular values', sv, ': one heavy and two light is possible there;')
say('       the bracket does not allow it: the two entries (i, j) and (j, i) are the SAME root\'s amount, equal in size, and the cycle invariant is -1: singular values (r, r, 0), r^2 = a^2 + b^2 + c^2')
# all five places: singular values with general amounts
am5 = {frozenset(p): sp.Symbol('h' + p[0] + p[1], positive=True) for p in PAIRS}
Ms5 = up_sign_table(EPS0, COLS[0])
M5 = sp.Matrix(5, 5, lambda i, j: 0 if i == j else Ms5[i][j] * am5[frozenset((PN[i], PN[j]))])
say('five places, all ten amounts: det =', sp.factor(M5.det()), '; rank (generic):', M5.rank(), '; char. polynomial of M M^T is x times a perfect square:',
    sp.simplify(sp.sqrt(sp.factor(sp.cancel((M5 * M5.T).charpoly(lam).as_expr() / lam))) ** 2 - sp.cancel((M5 * M5.T).charpoly(lam).as_expr() / lam)) == 0)
OUT['P3'] = dict(cycle_invariant='-1 on all ten triples, three colours', charpoly_MMT=str(sp.factor((M3 * M3.T).charpoly(lam).as_expr())))

# ===================================================================================================
say('\n=== E. P4: second-order routes to a diagonal up-type term ===')
h4X = LB0[('4', 'X')]
say('the root relation: Q_k + u^c_k + (mover between k and 4) + (mover between k and X) + (opposite of the neutral L on {4,X}) = 0  (movers named p>q as in run 1956: place weight +1 at p, -1 at q; a ten carries -1 at its place, so k>4 carries a ten from k to 4):')
chains = []
for k in '123':
    for c in COLS:
        a = qu(k, c)
        for b in UC:
            if places(b) != (k,): continue
            rest = neg(add(a, b))                     # must be the sum of two movers and one Higgs-type neutral root
            for hp, hh in list(LB0.items()) + [(p, r) for p, r in L0.items()]:
                for m1, m2 in itertools.combinations(MOV.values(), 2):
                    if add(add(m1, m2), hh) == rest:
                        chains.append((k, c, a, b, pstr(m1), pstr(m2), TL[hh].kind + ps(hp), inner(a, b)))
say('  relations Q_k + u^c_k + m + m\' + h = 0 (k in 1,2,3; m, m\' movers; h any neutral doublet root or its opposite):', len(chains))
cc = Counter((x[0], x[4], x[5], x[6]) for x in chains)
say('  by (k, movers, h), over colours:', {str(k): v for k, v in sorted(cc.items()) if '{4,X}' in k[3]})
say('  with h on {4,X}: per k:', dict(Counter(x[0] for x in chains if '{4,X}' in x[6])), '; kind of h:', set(x[6] for x in chains if '{4,X}' in x[6]),
    '; the u^c is the mass partner (anticolour; <Q, u^c> =', set(x[7] for x in chains if '{4,X}' in x[6]), ')')
say('  with h on other pairs: by pair of h:', dict(Counter(x[6] for x in chains if '{4,X}' not in x[6])))
# orderings: paths through roots
def walks(a, steps, target):
    n = 0; seqs = []
    for perm in itertools.permutations(steps):
        x = a; ok = True; mids = []
        for s in perm:
            x = add(x, s)
            if x not in INDEX: ok = False; break
            mids.append(TL[x].kind + '@' + ''.join(places(x)))
        if ok and x == target: n += 1; seqs.append(mids)
    return n, seqs
for k in '123':
    a = qu(k, COLS[0]); b = [b for b in UC if places(b) == (k,) and colkey(b) == tuple(-x for x in colkey(a))] or [x[3] for x in chains if x[0] == k and x[1] == COLS[0] and '{4,X}' in x[6]]
    b = [x[3] for x in chains if x[0] == k and x[1] == COLS[0] and '{4,X}' in x[6]][0]
    n, seqs = walks(a, [MOV[(k, '4')], MOV[(k, 'X')], h4X], neg(b))
    say(f'  k = {k}: orders of the three steps from Q_{k} to the opposite of u^c_{k} with every partial sum a root: {n} of 6:', seqs)
say('  charges close: movers and h are colourless and chargeless; Q(2/3) with u^c(-2/3) of the anticolour; the Higgs member is the neutral one')

# the up-type sector of one colour, 10 x 10: rows (colour 3, charge 2/3): Q_p, ubar_p; columns (3b, -2/3): u^c_p, Qbar_p
def sector(eps, c, amounts):
    rows = [qu(p, c) for p in PN]; rows += [neg(ucj(rows[IDX['1']], q)) if q != '1' else neg(ucj(rows[IDX['2']], '1')) for q in PN]
    cols = [neg(r) for r in rows[5:]] + [neg(r) for r in rows[:5]]
    rn = [f'Q{p}' for p in PN] + [f'ub{p}' for p in PN]; cn = [f'uc{p}' for p in PN] + [f'Qb{p}' for p in PN]
    M = sp.zeros(10, 10)
    for i, a in enumerate(rows):
        for j, b in enumerate(cols):
            if inner(a, b) == -1:
                r = neg(add(a, b))
                if r in amounts: M[i, j] = eps(a, b) * amounts[r]
    return M, rn, cn, rows, cols
v, vb, Mh, Mhb = sp.symbols('v vbar M Mbar')
AMT = {h4X: v, L0[('4', 'X')]: vb, MOV[('4', 'X')]: Mh, MOV[('X', '4')]: Mhb}
musym = {}
for k in '123':
    for o in '4X':
        musym[(o, k)] = sp.Symbol(f'm_{o}{k}'); musym[(k, o)] = sp.Symbol(f'm_{k}{o}')
        AMT[MOV[(o, k)]] = musym[(o, k)]; AMT[MOV[(k, o)]] = musym[(k, o)]
def effective(eps, c):
    M, rn, cn, rows, cols = sector(eps, c, AMT)
    Lr = [i for i, n in enumerate(rn) if n[-1] in '123']; Hr = [i for i, n in enumerate(rn) if n[-1] in '4X']
    Lc = [i for i, n in enumerate(cn) if n[-1] in '123']; Hc = [i for i, n in enumerate(cn) if n[-1] in '4X']
    mLL = M.extract(Lr, Lc); mLH = M.extract(Lr, Hc); mHL = M.extract(Hr, Lc); MHH = M.extract(Hr, Hc)
    eff = (mLL - mLH * MHH.inv() * mHL).applyfunc(sp.factor)
    return M, eff, [rn[i] for i in Lr], [cn[i] for i in Lc], MHH, [rn[i] for i in Hr], [cn[i] for i in Hc]
M10, EFF, erow, ecol, MHH, hr, hc = effective(EPS0, COLS[0])
say('the up-type sector of one colour: rows', erow + hr, 'columns', ecol + hc)
say('  amounts: v on the opposite of the neutral L on {4,X}, vbar on that L; M on the mover 4>X, Mbar on X>4; m_pq on the mover p>q between k = 1, 2, 3 and 4 or X (each direction its own symbol)')
say('  heavy block (rows', hr, ', columns', hc, '):', MHH.tolist(), ' det =', sp.factor(MHH.det()))
say('  entries used between light and heavy: light rows x heavy columns:', (M10.extract([i for i in range(10) if (['Q1','Q2','Q3','Q4','QX','ub1','ub2','ub3','ub4','ubX'][i])[-1] in '123'], list(range(10)))).tolist())
blk = EFF.extract([0, 1, 2], [0, 1, 2])
say('  effective table after the heavy states are taken out, block (Q_k, u^c_l), k, l = 1, 2, 3:')
for i in range(3): say('     ', [str(blk[i, j]) for j in range(3)])
say('  P4 its diagonal (the term for generation k with itself):', [str(blk[i, i]) for i in range(3)], ' -> all zero:', all(blk[i, i] == 0 for i in range(3)))
say('  the block is antisymmetric up to signs of rows and columns: |entry (k,l)| = |entry (l,k)|:', all(sp.simplify(blk[i, j] ** 2 - blk[j, i] ** 2) == 0 for i in range(3) for j in range(3)),
    '; cycle invariant:', sp.simplify(blk[0, 1] * blk[1, 2] * blk[2, 0] / (blk[0, 2] * blk[2, 1] * blk[1, 0])), '; det:', sp.simplify(blk.det()))
# the two chains for k = 1 one by one: coefficient of v at first order
d1 = sp.series(sp.together(blk[0, 1]), v, 0, 2).removeO()
say('  off-diagonal entry (1, 2) to first order in v:', sp.factor(d1.subs(vb, 0)) if d1 != 0 else 0)
blk2 = EFF.extract([0, 1, 2], [3, 4, 5])
say('  block (Q_k, Qbar_l): the generation tied to the OPPOSITE roots of the three generations, at v = 0:')
for i in range(3): say('     ', [str(sp.factor(blk2[i, j].subs({v: 0, vb: 0}))) for j in range(3)])
# the two chains with their signs, explicitly (k = 1): Q_1 -> Qb_X / Qb_4
def chain_terms(eps, c, k):
    M, rn, cn, rows, cols = sector(eps, c, AMT)
    ri = {n: i for i, n in enumerate(rn)}; ci = {n: i for i, n in enumerate(cn)}
    t1 = M[ri[f'Q{k}'], ci['QbX']] * M[ri['Q4'], ci['ucX']] * M[ri['ub4'], ci[f'uc{k}']] / (M[ri['Q4'], ci['QbX']] * M[ri['ub4'], ci['ucX']])
    t2 = M[ri[f'Q{k}'], ci['Qb4']] * M[ri['QX'], ci['uc4']] * M[ri['ubX'], ci[f'uc{k}']] / (M[ri['QX'], ci['Qb4']] * M[ri['ubX'], ci['uc4']])
    return sp.simplify(t1), sp.simplify(t2)
for k in '123':
    t1, t2 = chain_terms(EPS0, COLS[0], k)
    say(f'  k = {k}: the two orders of the chain: Q_k > 4 with u^c_k > X: {t1};  Q_k > X with u^c_k > 4: {t2};  sum: {sp.simplify(t1 + t2)}')
# E2: the whole sector as one antisymmetric table up to signs of rows and columns
ALLAMT = {}
for p_ in PAIRS:
    ALLAMT[LB0[p_]] = sp.Symbol('hb' + p_[0] + p_[1]); ALLAMT[L0[p_]] = sp.Symbol('h' + p_[0] + p_[1])
for kk_, r_ in MOV.items(): ALLAMT[r_] = sp.Symbol('m_' + kk_[0] + kk_[1])
def whole_antisym(eps, c):
    M, rn, cn, rows, cols = sector(eps, c, ALLAMT)
    # columns are matched to rows: Q_p <-> u^c_p, ubar_p <-> Qbar_p (same order in rn, cn)
    same = all((M[i, j] == 0 and M[j, i] == 0) or sp.simplify(M[i, j] ** 2 - M[j, i] ** 2) == 0 for i in range(10) for j in range(10))
    z = {0: 0}; qq = deque([0]); ok = True
    while qq:
        i = qq.popleft()
        for j in range(10):
            if i == j or M[i, j] == 0: continue
            cbit = 0 if sp.simplify(M[i, j] + M[j, i]) == 0 else 1          # 0: already antisymmetric, 1: symmetric
            if j not in z: z[j] = z[i] ^ cbit; qq.append(j)
            elif z[j] != z[i] ^ cbit: ok = False
    return same, ok and len(z) == 10, all(M[i, i] == 0 for i in range(10)), sum(1 for i in range(10) for j in range(10) if M[i, j] != 0)
wa = whole_antisym(EPS0, COLS[0])
say('E2 the whole up-type sector of one colour (rows Q_p, ubar_p; columns u^c_p, Qbar_p; p = 1..X; an amount on each of the 20 neutral doublet roots and 20 movers, 40 symbols):')
say('   entries (i, j) and (j, i) carry the same root\'s amount:', wa[0], '; signs of rows and columns exist that make the 10 x 10 table antisymmetric:', wa[1], '; diagonal zero:', wa[2], '; nonzero entries:', wa[3])
say('   so with any amounts on roots, taking any matched set of states out leaves an antisymmetric table: no term of Q_k with u^c_k at any order of this kind')
# E3: what would lift it: an amount in the direction of hypercharge (not on a root), which tells Q (1/6) from u^c (-2/3)
yv_ = sp.Symbol('y')
def effective_y(eps, c):
    M, rn, cn, rows, cols = sector(eps, c, AMT)
    for i, a in enumerate(rows):
        for j, b in enumerate(cols):
            if add(a, b) == ZERO: M[i, j] = eps(a, b) * sp.Rational(TL[a].Y.numerator, TL[a].Y.denominator) * yv_
    Lr = [i for i, n in enumerate(rn) if n[-1] in '123']; Hr = [i for i, n in enumerate(rn) if n[-1] in '4X']
    eff = M.extract(Lr, Lr) - M.extract(Lr, Hr) * M.extract(Hr, Hr).inv() * M.extract(Hr, Lr)
    return eff
EY = effective_y(EPS0, COLS[0])
dfull = [sp.factor(sp.together(EY[i, i]).subs(vb, 0)) for i in range(3)]
dyl = [sp.factor(sp.diff(x, yv_).subs(yv_, 0)) for x in dfull]
assert all(x.subs(yv_, 0) == 0 for x in dfull)
say('E3 exploration, not a result: add an amount y along hypercharge (in the part of E8 that is not a root; entry -+ y Y between a root and its opposite; Q has Y = 1/6, u^c has -2/3):')
say('   the term of Q_k with u^c_k (vbar = 0), exact:', [str(x) for x in dfull]); say('   to first order in y:', [str(yv_ * x) for x in dyl], ' ; 5/6 = Y(Q) - Y(u^c) = 1/6 + 2/3')
say('   the direct term of Q_k with its own opposite root at first order in y:', [str(sp.factor(sp.diff(sp.together(EY[i, i + 3]).subs({v: 0, vb: 0}), yv_).subs(yv_, 0))) for i in range(3)])
OUT['P4'] = dict(relations_on_4X=dict(Counter(x[0] for x in chains if '{4,X}' in x[6])), diagonal=[str(blk[i, i]) for i in range(3)], block=[[str(blk[i, j]) for j in range(3)] for i in range(3)])

# ===================================================================================================
say('\n=== F. Item 6: one Higgs-type choice for all three kinds? ===')
ej = [(a, b, neg(add(a, b))) for a in ROOTS if TL[a].kind == 'L' and TL[a].charge == -1 for b in ROOTS if TL[b].kind == 'e^c' and inner(a, b) == -1]
ej = [(a, b, h) for a, b, h in ej if TL[h].kind in ('L', 'Lbar')]
dj = [(a, b, neg(add(a, b))) for a in QD for b in ROOTS if TL[b].kind == 'd^c' and inner(a, b) == -1]
dj = [(a, b, h) for a, b, h in dj if TL[h].kind in ('L', 'Lbar')]
say('kinds of the joining root: charged lepton', dict(Counter((TL[h].kind, str(TL[h].charge)) for a, b, h in ej)), ' down', dict(Counter((TL[h].kind, str(TL[h].charge)) for a, b, h in dj)),
    ' up', dict(Counter((TL[h].kind, str(TL[h].charge)) for a, b, h in up)))
say('so the charged lepton and the down type use the neutral L on a pair; the up type uses the OPPOSITE of a neutral L (the same field\'s conjugate)')
def joined(S):
    """S: set of pairs carrying an amount (on the neutral L and on its opposite). Returns ranks on the generations 1, 2, 3."""
    # e: e^c at k with L on GEN[k]; d: Q at k with d^c on GEN[k]; up: Q at i with u^c at j, i, j in 1,2,3
    e_ok = {k: any(places(b) == (k,) and places(a) == GEN[k] and tuple(sorted(places(h), key=IDX.get)) in S for a, b, h in ej) for k in GEN}
    d_ok = {k: any(places(a) == (k,) and places(b) == GEN[k] and tuple(sorted(places(h), key=IDX.get)) in S for a, b, h in dj) for k in GEN}
    amt = {frozenset(p): sp.Symbol('s' + p[0] + p[1], positive=True) for p in S}
    Ms = up_sign_table(EPS0, COLS[0], ['1', '2', '3'])
    Mu = sp.Matrix(3, 3, lambda i, j: 0 if i == j else Ms[i][j] * amt.get(frozenset((PN[i], PN[j])), 0))
    touched = sorted(set(p for i in range(3) for j in range(3) if Mu[i, j] != 0 for p in (PN[i], PN[j])))
    return sum(e_ok.values()), sum(d_ok.values()), Mu.rank(), touched
tri = [('1', '2'), ('1', '3'), ('2', '3')]
for S in ([('4', 'X')], [('4', 'X'), ('1', '2')], [('4', 'X'), ('1', '2'), ('1', '3')], [('4', 'X')] + tri):
    e, d, u, t = joined(set(S))
    say(f'  amounts on {[ps(p) for p in S]}: generations with a charged-lepton join {e}, with a down join {d}; up-type tens joined {t}, rank of the up-type table {u}')
best = Counter()
for n in range(1, 11):
    for S in itertools.combinations(PAIRS, n):
        e, d, u, t = joined(set(S))
        best[(n, e, d, len(t), u)] += 1
say('  all 1023 sets of pairs: (number of pairs, lepton joins, down joins, up-type tens of 1,2,3 joined, rank of the up-type table on 1,2,3): count')
for k in sorted(best):
    if k[1] == 3 and k[2] == 3: say('     ', k, best[k])
say('  largest rank of the up-type table on generations 1, 2, 3 over all sets:', max(k[4] for k in best), ' (an antisymmetric 3 x 3 table has rank 0 or 2)')
p3 = {places(a)[0]: places(act(Pt, a))[0] for a in ROOTS if TL[a].kind == 'e^c'}
say('  the turn of three on places:', p3, '; it carries the three pairs of 1, 2, 3 round and fixes {4,X}; root by root: opposite-neutrino roots on {1,2},{1,3},{2,3} ->',
    [ps(tuple(sorted(places(act(Pt, LB0[p])), key=IDX.get))) + ('' if act(Pt, LB0[p]) in LB0.values() else '(not a neutral opposite)') for p in tri])
pw = {places(a)[0]: places(act(W, a))[0] for a in ROOTS if TL[a].kind == 'e^c'}
say('  the tick on places:', pw, '; sets of pairs it keeps: the five neighbour pairs and the five non-neighbour pairs (CRY-1114 (5)); neither is {4,X} with the triangle')
# old dictionary
say('  --- the other dictionary (old labels, read directly on the roots) ---')
def old_tab(kl, kr):
    t = Counter(); hk = Counter()
    for a in ROOTS:
        if OL[a].kind != kl: continue
        for b in ROOTS:
            if OL[b].kind == kr and inner(a, b) == -1:
                h = neg(add(a, b)); t[(OL[a].generation, OL[b].generation)] += 1; hk[(OL[h].kind, str(OL[h].charge))] += 1
    return t, hk
for nm, kl, kr in (('up', 'u', 'u^c'), ('down', 'd', 'd^c'), ('charged lepton', 'e', 'e^c'), ('neutrino', 'nu', 'nu^c')):
    t, hk = old_tab(kl, kr)
    say(f'  old labels, {nm}: joins by (copy of the left, copy of the right):', {str(k): v for k, v in sorted(t.items())}, ' joiner kinds:', dict(hk), ' diagonal joins:', sum(v for k, v in t.items() if k[0] == k[1]))
    say(f'      <left, right> in the same copy:', dict(Counter(inner(a, b) for a in ROOTS if OL[a].kind == kl for b in ROOTS if OL[b].kind == kr and OL[a].generation == OL[b].generation)))
# cycle invariant in the old labels, up type
ocol = sorted(set(OL[r].colour for r in ROOTS if OL[r].kind == 'u'))
def old_M(eps, col):
    us = {OL[r].generation: r for r in ROOTS if OL[r].kind == 'u' and OL[r].colour == col}
    M = [[0] * 4 for _ in range(4)]
    for j in range(1, 5):
        for k in range(1, 5):
            bs = [b for b in ROOTS if OL[b].kind == 'u^c' and OL[b].generation == k and inner(us[j], b) == -1]
            if bs: assert len(bs) == 1; M[j - 1][k - 1] = eps(us[j], bs[0])
    return M
for col in ocol:
    M = old_M(EPS0, col)
    say('  old labels, up type, colour', col, 'signs:', M, ' cycle invariants on the four triples of copies:', {k: str(v) for k, v in cyc_inv(M, ['1', '2', '3', '4']).items()})
say('  old labels: the Higgs-shaped root that joins u of copy j with u^c of copy k is the same for (j, k) and (k, j):',
    all(len(set(neg(add(a, b)) for a in ROOTS if OL[a].kind == 'u' for b in ROOTS if OL[b].kind == 'u^c' and inner(a, b) == -1 and {OL[a].generation, OL[b].generation} == {j, k})) == 1 for j in range(1, 5) for k in range(j + 1, 5)))

# ===================================================================================================
say('\n=== G. Item 7: day counts of the up-type joins beside e and d ===')
def S_of(a, b, h, th=THETA, orb=None):
    hh = dots(h, th) if orb is None else tuple(inner(x, th) for x in orb[h])
    M = meet(a, b) if orb is None else tuple(inner(x, b) for x in orb[a])
    assert M[0] == -1
    return (sum(1 for t in range(30) if hh[t] and M[t] != 0), sum(hh[t] * M[t] for t in range(30)), (sum(1 for x in M if x < 0), sum(1 for x in M if x == 0), sum(1 for x in M if x > 0)))
ut = defaultdict(set)
for a, b, h in up: ut[(places(a)[0], places(b)[0])].add(S_of(a, b, h))
say('up type: (Q at, u^c at): (blind sum S1, signed sum S2, ticks with M = -1, 0, +1) over the three colours:')
for p in PN: say('   ', '  '.join(f'{p}{q}:' + (','.join(f'{s[0]}/{s[1]:+d}' for s in sorted(ut[(p, q)])) if p != q else '   -  ') for q in PN))
say('   M counts (all 60):', set(s[2] for v in ut.values() for s in v), '; S1 values:', sorted(set(s[0] for v in ut.values() for s in v)), '; S2 by (neighbours on the ring):',
    {nm: dict(Counter(s[1] for kk, v in ut.items() if neigh(tuple(sorted(kk, key=IDX.get))) == t for s in v)) for nm, t in (('neighbours', True), ('not neighbours', False))}, '(ordered pairs)')
say('   on the three generations: (1,2),(2,1):', sorted(ut[('1', '2')] | ut[('2', '1')]), ' (1,3),(3,1):', sorted(ut[('1', '3')] | ut[('3', '1')]), ' (2,3),(3,2):', sorted(ut[('2', '3')] | ut[('3', '2')]))
for nm, js in (('e', ej), ('d', dj)):
    rows = sorted(set(((places(b)[0] if nm == 'e' else places(a)[0]),) + S_of(a, b, h)[:2] for a, b, h in js if tuple(sorted(places(h), key=IDX.get)) == ('4', 'X')))
    say(f'   {nm} through the root on {{4,X}} (run 1956): (ten at, S1, S2):', rows)
say('   through the root on {4,X} the up type joins only (4, X) and (X, 4):', sorted(ut[('4', 'X')] | ut[('X', '4')]))
OUT['item7'] = {f'{k[0]}{k[1]}': sorted([list(map(str, s)) for s in v]) for k, v in ut.items()}

# ===================================================================================================
say('\n=== H. Hostile check ===')
# (1) the cocycle
res = []
orders = [list(range(8)), list(reversed(range(8)))] + [random.sample(range(8), 8) for _ in range(6)]
for n, od in enumerate(orders):
    for rep in range(2):
        flip = None if rep == 0 else {r: random.choice((1, -1)) for r in ROOTS}
        eps = make_eps(od, flip)
        inv = set(v for c in COLS for v in cyc_inv(up_sign_table(eps, c)).values())
        raw = [(all(Ms[i][j] == Ms[j][i] for i in range(5) for j in range(5)), all(Ms[i][j] == -Ms[j][i] for i in range(5) for j in range(5))) for Ms in [up_sign_table(eps, c) for c in COLS]]
        M3x = table3(eps, COLS[1]); cp = sp.factor((M3x * M3x.T).charpoly(lam).as_expr())
        _, eff, *_ = effective(eps, COLS[2]); bl = eff.extract([0, 1, 2], [0, 1, 2])
        t = [chain_terms(eps, COLS[0], k) for k in '123']
        res.append((n, rep, inv == {Fr(-1)}, raw, str(cp), all(bl[i, i] == 0 for i in range(3)), all(sp.simplify(x + y) == 0 for x, y in t), jac(eps, 400) if rep == 0 else '-'))
say('cocycles tried: 8 orders of the simple roots (the given one, its reverse, 6 random), each plain and with random signs on the 240 root vectors:')
say('   cycle invariant -1 everywhere:', all(r[2] for r in res), '; raw tables (symmetric, antisymmetric) per colour vary:', sorted(set(str(r[3]) for r in res))[:6], '...')
say('   char. polynomial of M M^T on the three generations, all the same:', set(r[4] for r in res))
say('   P4 diagonal zero in all:', all(r[5] for r in res), '; the two orders of the chain cancel in all:', all(r[6] for r in res), '; Jacobi failures:', [r[7] for r in res if r[1] == 0])
# (2) the order of the tick and the position of the labels
omat = {tick.tick_matrix(o).tobytes(): o for o in tick.all_orders()}
say('orders of the tick:', len(tick.all_orders()), '; distinct matrices:', len(omat))
G = {tick.STANDARD_ORDER: np.eye(8, dtype=np.int64)}; q = deque([tick.STANDARD_ORDER])
while q:
    o = q.popleft(); Wo = tick.tick_matrix(o)
    for s in REFL:
        W2 = s @ Wo @ s
        o2 = omat.get(W2.tobytes())
        if o2 is not None and o2 not in G: G[o2] = s @ G[o]; q.append(o2)
say('orders reached from the standard one by conjugating with single reflections:', len(G), '; each W_o = g W g^-1 checked:', all(np.array_equal(tick.tick_matrix(o), g @ W @ ginv(g)) for o, g in G.items()))
tri_up = [(a, b, h) for a, b, h in up if places(a)[0] in '123' and places(b)[0] in '123']
def prof(th):
    d = defaultdict(set)
    for a, b, h in tri_up: d[frozenset(places(a) + places(b))].add(S_of(a, b, h, th)[:2])
    return tuple(tuple(sorted(d[frozenset(p)])) for p in tri)
prof_std = prof(THETA)
say('standard order: (S1, S2) of the up joins on {1,2}, {1,3}, {2,3}:', prof_std)
# labels carried with the tick (the whole structure conjugated), the stack's direction theta kept: same as theta -> g^-1 theta in the standard frame
cnt = Counter()
for o in tick.all_orders():
    g = G[o]
    th = tuple(int(x) for x in ginv(g) @ np.array(THETA, dtype=np.int64)); cnt[prof(th)] += 1
say('labels carried along with the tick, the highest root kept (256 positions): distinct profiles:', len(cnt))
for k, n in cnt.most_common(8): say('    ', n, k)
s1set = sorted(set(s[0] for k in cnt for pr in k for s in pr)); s2set = sorted(set(s[1] for k in cnt for pr in k for s in pr))
say('   S1 values met:', s1set, '; S2 values met:', s2set)
# labels kept, tick order changed (a handful)
say('labels kept where they are, the tick taken in another order (first 6 of the list): the meeting counts between Q and u^c, and (S1, S2):')
for o in tick.all_orders()[:6]:
    Wo = tick.tick_matrix(o); P = [np.linalg.matrix_power(Wo, t) for t in range(30)]
    orb = {r: [act(P[t], r) for t in range(30)] for r in set(x for tr in tri_up for x in tr)}
    d = defaultdict(set); mc = set()
    for a, b, h in tri_up:
        s = S_of(a, b, h, THETA, orb); d[frozenset(places(a) + places(b))].add(s[:2]); mc.add(s[2])
    say('    order', o, ':', tuple(tuple(sorted(d[frozenset(p)])) for p in tri), ' M counts', sorted(mc))
say('what does not depend on the order or the position at all: the triples, the places, the cocycle\'s invariant, the singular values, the vanishing diagonal (no tick enters them)')
OUT['hostile'] = dict(cocycles=len(res), invariant_all=all(r[2] for r in res), diag_zero_all=all(r[5] for r in res), profiles=len(cnt))
open(os.path.join(HERE, 'out.txt'), 'w').write('\n'.join(LOG) + '\n')
json.dump(OUT, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
