"""Run 1985: a mark on the ring of five. Joining amount and mover amounts together as ONE operator ad(Phi) on the states of one charge and colour.
Exact (integers, Fractions, sympy). Tick's own labels, standard order, one colour. Helpers copied from run 1979 / 1968 (labels, sign, Tits lift, sectors).
Writes only into this folder."""
import sys, os, itertools, time
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
from fractions import Fraction as Fr
from collections import defaultdict
import numpy as np
import sympy as sp
from physics import e8, tick, labels
from physics.e8 import ROOTS, CARTAN, neg, inner

T0 = time.time()
LOG = []
def say(*a):
    s = ' '.join(str(x) for x in a); print(s); LOG.append(s); sys.stdout.flush()
def add(a, b): return tuple(x + y for x, y in zip(a, b))
RSET = set(ROOTS)
TL = {r: labels.tick_frame_label(r) for r in ROOTS}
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
assert len(MOV) == 20 and len(L0) == 10
def dist(p, q): d = abs(IDX[p] - IDX[q]); return min(d, 5 - d)          # steps round the ring 1,2,3,4,X
def is_side(p, q): return dist(p, q) == 1

# ---- the sign of the bracket: run 1959 / 1968's standard choice ---------------------------------------
ADJ = [(i, j) for i in range(8) for j in range(8) if i != j and CARTAN[i][j] == -1]
FIRST = [(i, j) for (i, j) in ADJ if i < j]
def eps(a, b):
    n = sum(a[i] * b[i] for i in range(8)) + sum(a[i] * b[j] for i, j in FIRST)
    return -1 if n % 2 else 1
def sgm(r): return eps(r, neg(r))
def sector_rows(charge, colour, gauge=False):
    rs = [r for r in ROOTS if TL[r].charge == charge and ckey(r) == colour and (gauge or cls(r) != 'gauge')]
    return sorted(rs, key=lambda r: (cls(r) == 'gauge', TL[r].kind, len(places(r)), [IDX[p] for p in places(r)]))
COLS3 = sorted(set(ckey(r) for r in ROOTS if TL[r].kind == 'Q'))
C0 = (0, 0, 0); C1 = COLS3[0]

say('Run 1985. A mark on the ring of five: joining amount v and mover amounts eps_s (sides), eps_d (diagonals) as one operator ad(Phi).')
say('Sign convention: [E_a, E_b] = eps(a, b) E_(a+b), eps(a, b) = (-1)^(sum a_i b_i + sum over joined nodes i<j of a_i b_j) in simple-root coordinates (run 1959/1968 standard choice);')
say('  [E_a, E_-a] = sgm(a) H_a, sgm(a) = eps(a, -a); [H_i, E_a] = <alpha_i, a> E_a.')

# ---- 0. checks of the bracket ---------------------------------------------------------------------------
say('\n=== 0. Checks of the bracket ===')
assert all(sgm(r) == -1 for r in ROOTS); say('sgm(a) = -1 for all 240 roots (so [E_a, E_-a] = -H_a).')
n_anti = sum(1 for a in ROOTS for b in ROOTS if inner(a, b) == -1 and eps(a, b) != -eps(b, a))
say('antisymmetry eps(a, b) = -eps(b, a) on all', sum(1 for a in ROOTS for b in ROOTS if inner(a, b) == -1), 'ordered pairs with a + b a root: failures', n_anti); assert n_anti == 0
RI = {r: i for i, r in enumerate(ROOTS)}
CM = np.array(CARTAN, dtype=np.int64)
def ad_full_root(r):
    M = np.zeros((248, 248))
    Cr = CM @ np.array(r)
    for b in ROOTS:
        ip = inner(r, b)
        if ip == -1: M[RI[add(r, b)], RI[b]] = eps(r, b)
        elif ip == -2:
            for i in range(8): M[240 + i, RI[b]] = sgm(r) * r[i]
    for i in range(8): M[RI[r], 240 + i] = -Cr[i]
    return M
def ad_full_H(coef):                                       # sum coef_i H_i
    M = np.zeros((248, 248))
    for b in ROOTS: M[RI[b], RI[b]] = sum(coef[i] * int((CM @ np.array(b))[i]) for i in range(8))
    return M
GENS = list(MOV.values()) + list(L0.values()) + list(LB0.values())
ADF = {}
def adf(r):
    if r not in ADF: ADF[r] = ad_full_root(r)
    return ADF[r]
nj = bad = 0
for x in GENS:
    for y in GENS:
        ip = inner(x, y)
        if ip == -1: rhs = eps(x, y) * adf(add(x, y))
        elif ip == -2: rhs = ad_full_H([sgm(x) * x[i] for i in range(8)])
        else: rhs = np.zeros((248, 248))
        lhs = adf(x) @ adf(y) - adf(y) @ adf(x)
        nj += 1; bad += int(np.abs(lhs - rhs).max() != 0)
say(f'Jacobi, as ad([x, y]) = [ad x, ad y] on all 248 basis elements, for all {nj} ordered pairs x, y among the 40 root vectors used (20 movers, 10 neutral L, 10 neutral L-bar): failures {bad}'); assert bad == 0
# the tick's turn of five: W^6 fixes gauge roots and cycles the places
Wm = tick.tick_matrix(); W6 = np.linalg.matrix_power(np.array(Wm, dtype=np.int64), 6)
act6 = lambda r: tuple(int(x) for x in W6 @ np.array(r))
ok_g = all(act6(r) == r for r in ROOTS if cls(r) == 'gauge')
nxt = {PN[i]: PN[(i + 1) % 5] for i in range(5)}
ok_m = all(places(act6(m)) == (nxt[p], nxt[q]) for (p, q), m in MOV.items())
ok_1 = all(places(act6(r)) == (nxt[places(r)[0]],) for r in ROOTS if cls(r) == 'matter' and len(places(r)) == 1)
say(f'W^6 fixes all gauge roots: {ok_g}; moves every mover p>q to (p+1)>(q+1): {ok_m}; every one-place state to the next place: {ok_1} (ring 1 -> 2 -> 3 -> 4 -> X -> 1).')

# ---- 1. the operator ------------------------------------------------------------------------------------
say('\n=== 1. The operator ===')
QU = sorted([r for r in ROOTS if TL[r].kind == 'Q' and TL[r].charge == Fr(2, 3) and ckey(r) == C1], key=lambda r: IDX[places(r)[0]])
QUI = {r: i for i, r in enumerate(QU)}
SIG = {}; HOP = {}
for pq, m in MOV.items():
    hits = [(k, add(m, k)) for k in QU if inner(m, k) == -1 and add(m, k) in QUI]
    assert len(hits) == 1
    src, dst = hits[0]; SIG[m] = eps(m, src); HOP[m] = (places(src)[0], places(dst)[0])
say('Normalisation of the movers: e_m = sigma_m E_m with sigma_m = +-1 chosen so that e_m takes the up-type quark doublet state at its source place to +1 times the one at its target place')
say('  (a plain matrix unit on the five Q states). Mover label p>q:', 'source q, target p' if all(HOP[m] == (q, p) for (p, q), m in MOV.items()) else ('source p, target q' if all(HOP[m] == (p, q) for (p, q), m in MOV.items()) else 'mixed'))
say('  sigma_m:', {nm(m): SIG[m] for m in MOV.values()})
v_, es, ed, a_, b_, t_ = sp.symbols('v eps_s eps_d a b t', real=True)
x_ = sp.Symbol('x')          # plain: charpoly gives back a plain symbol
def phi_field(join, hs=es, hd=ed, jsign=-1):
    """Phi = sum_J amount_J (E_h + jsign E_-h), h = neutral L-bar root on J;  + sum over the 20 movers of amount e_m (side: hs, diagonal: hd)."""
    phi = defaultdict(lambda: sp.Integer(0))
    for J, amt in join.items():
        phi[LB0[J]] += amt; phi[L0[J]] += jsign * amt
    for pq, m in MOV.items():
        phi[m] += (hs if is_side(*pq) else hd) * SIG[m]
    return {r: c for r, c in phi.items() if c != 0}
def ad_on(phi, basis, cartan=False):
    idx = {r: i for i, r in enumerate(basis)}; nb = len(basis); n = nb + (8 if cartan else 0)
    M = sp.zeros(n, n); leak = set()
    for r, c in phi.items():
        Cr = CM @ np.array(r)
        for b in basis:
            ip = inner(r, b)
            if ip == -1:
                s = add(r, b)
                if s in idx: M[idx[s], idx[b]] += c * eps(r, b)
                else: leak.add((nm(b), nm(s)))
            elif ip == -2 and cartan:
                for i in range(8): M[nb + i, idx[b]] += c * sgm(r) * r[i]
        if cartan:
            for i in range(8): M[idx[r], nb + i] += -c * int(Cr[i])
    return M, leak
SECT = {'up': sector_rows(Fr(2, 3), C1, True), 'down': sector_rows(Fr(-1, 3), C1, True), 'lepton': sector_rows(Fr(1), C0, True)}
MATTER = {k: [r for r in s if cls(r) != 'gauge'] for k, s in SECT.items()}
NEU = sector_rows(Fr(0), C0)
for k, s in SECT.items(): say(f'  sector {k}: {len(s)} states:', [nm(r) for r in s])
say(f'  neutral colourless: {len(NEU)} root vectors (20 movers, 10 L0, 10 Lb0) and the 8 Cartan elements')
# Hermiticity fixes the relative sign of E_h and E_-h
for js in (1, -1):
    oks = []
    for k in SECT:
        M, leak = ad_on(phi_field({('4', 'X'): v_}, jsign=js), SECT[k]); oks.append(M == M.T)
    say(f'  Phi_J = v (E_h {"+" if js > 0 else "-"} E_-h): ad(Phi) symmetric on up, down, lepton sectors (root-vector basis): {oks}')
JS = -1
M, leak = ad_on(phi_field({('4', 'X'): v_}, jsign=JS), MATTER['lepton']); say('  with the gauge state left out, what the operator takes out of the lepton matter states:', sorted(leak))
M, leak = ad_on(phi_field({('4', 'X'): v_}, jsign=JS), MATTER['down']); say('  ... down matter states:', sorted(leak))
M, leak = ad_on(phi_field({('4', 'X'): v_}, jsign=JS), SECT['up']); say('  ... up states:', sorted(leak))
def H_of(kind, J, gauge=False, hs=es, hd=ed, extra=None):
    join = {J: v_}
    if extra: join.update(extra)
    basis = SECT[kind] if gauge else MATTER[kind]
    M, _ = ad_on(phi_field(join, hs, hd, JS), basis)
    assert M == M.T
    return M, basis
def blocks(kind, J):
    M, basis = H_of(kind, J)
    say(f'\n  --- {kind}, J = {"".join(J)}: operator on', [nm(r) for r in basis])
    for i, r in enumerate(basis):
        row = [f'{nm(basis[j])}: {M[i, j]}' for j in range(len(basis)) if M[i, j] != 0]
        say(f'     {nm(r):6s} | ' + ', '.join(row))
    left = [i for i, r in enumerate(basis) if TL[r].kind == ('Q' if kind != 'lepton' else 'e^c')]
    right = [i for i in range(len(basis)) if i not in left]
    LL, RR, LR = M.extract(left, left), M.extract(right, right), M.extract(left, right)
    say(f'     left-left block has v: {LL.has(v_)}; right-right has v: {RR.has(v_)}; left-right has eps: {LR.has(es) or LR.has(ed)}')
    return M, basis, left, right
for kind in ('up', 'down', 'lepton'): blocks(kind, ('4', 'X'))

# ---- Newton polygon ------------------------------------------------------------------------------------
def val_lead(expr, t):
    """lowest power of t and its coefficient, of a polynomial in t."""
    expr = sp.expand(expr)
    if expr == 0: return None, 0
    p = sp.Poly(expr, t); mons = sorted(p.terms(), key=lambda mc: mc[0][0])
    return mons[0][0][0], sp.factor(mons[0][1])
def newton(P, x, t):
    """P polynomial in x with coefficients polynomial in t. Returns [(power, multiplicity, edge polynomial)] for the roots x ~ c t^power."""
    P = sp.Poly(sp.expand(P), x); n = P.degree()
    pts = {}
    for (k,), c in P.terms():
        vl, lc = val_lead(c, t)
        if vl is not None: pts[k] = (vl, lc)
    ks = sorted(pts); out = []
    k0 = ks[0]
    if k0 > 0: out.append((sp.oo, k0, x ** k0))
    cur = k0
    while cur < n:
        best = None
        for k in ks:
            if k <= cur: continue
            sl = sp.Rational(pts[k][0] - pts[cur][0], k - cur)
            if best is None or sl < best[0] or (sl == best[0] and k > best[1]): best = (sl, k)
        sl, kn = best
        edge = sum(pts[k][1] * x ** (k - cur) for k in ks if cur <= k <= kn and pts[k][0] - pts[cur][0] == sl * (k - cur))
        out.append((-sl, kn - cur, sp.factor(edge)))
        cur = kn
    return sorted(out, key=lambda z: (-z[0] if z[0] != sp.oo else -10 ** 6))
def show_newton(P, t, tag):
    res = newton(P, x_, t)
    say(f'     {tag}:')
    for pw, mult, edge in res:
        say(f'        power {"exact zero" if pw == sp.oo else pw}: {mult} eigenvalue(s); leading coefficients c are the roots of {edge}')
    return res
from sympy.polys.matrices import DomainMatrix
def cpoly_raw(M):
    dm = DomainMatrix.from_Matrix(M); cp = dm.charpoly(); n = M.rows
    return sp.expand(sum(dm.domain.to_sympy(c) * x_ ** (n - i) for i, c in enumerate(cp)))
def cpoly(M):
    return sp.factor(cpoly_raw(M))
def qrank(M, sub):
    return DomainMatrix.from_Matrix(M.subs(sub, simultaneous=True)).rank()

# ---- 2. characteristic polynomials and leading powers -----------------------------------------------------
say('\n=== 2. Characteristic polynomials det(x - ad(Phi)) and leading powers; matter states only unless said ===')
PHI = (1 + sp.sqrt(5)) / 2
RATIOS = [('sides only (eps_d = 0)', 1, 0), ('diagonals only (eps_s = 0)', 0, 1), ('eps_d/eps_s = 1', 1, 1), ('eps_d/eps_s = golden ratio', 1, PHI), ('eps_d/eps_s = 1/golden', PHI, 1), ('eps_d/eps_s = 2/3 (generic)', 3, 2), ('eps_d/eps_s = -2/3', 3, -2), ('eps_d/eps_s = phi^-2 (band zero)', PHI ** 2, 1), ('eps_d/eps_s = phi^2 (band zero)', 1, PHI ** 2)]
CP = {}
for J in (('4', 'X'), ('1', 'X'), ('2', 'X'), ('1', '3'), ('1', '2')):
    say(f'\n--- joining root on J = {"".join(J)} ({"a side" if is_side(*J) else "a diagonal"} of the pentagon) ---')
    for kind in ('up', 'down', 'lepton'):
        M, basis = H_of(kind, J)
        P = cpoly(M); CP[(kind, J)] = sp.expand(P)
        say(f'  {kind} ({len(basis)} states): {P}')
        say(f'     at eps = 0: {sp.factor(P.subs({es: 0, ed: 0}))};   at v = 0: {sp.factor(P.subs(v_, 0))}')
        say(f'     even in x: {sp.expand(P - P.subs(x_, -x_)) == 0}; even in v: {sp.expand(P - P.subs(v_, -v_)) == 0}; unchanged by eps -> -eps (both): {sp.expand(P - P.subs({es: -es, ed: -ed}, simultaneous=True)) == 0}')
        say(f'     sides only (eps_d = 0): {sp.factor(P.subs(ed, 0))}')
        say(f'     diagonals only (eps_s = 0): {sp.factor(P.subs(es, 0))}')
        say(f'     eps_d = eps_s: {sp.factor(P.subs(ed, es))};   eps_d = -eps_s: {sp.factor(P.subs(ed, -es))}')
        if J in (('4', 'X'), ('2', 'X')):
            for tag, s, d in RATIOS:
                Pt = sp.expand(P.subs({es: t_ * s, ed: t_ * d}, simultaneous=True))
                show_newton(Pt, t_, f'small hopping, eps = t x ({s}, {d}) [{tag}], v fixed: eigenvalues x ~ c t^power')
            for tag, s, d in RATIOS[:3] + RATIOS[5:6]:
                Pt = sp.expand(P.subs({es: s, ed: d, v_: t_}, simultaneous=True))
                show_newton(Pt, t_, f'small joining amount, v = t, eps = ({s}, {d}) [{tag}]: eigenvalues x ~ c t^power')
say('\n  Same polynomial for the two sides {4,X}, {1,X}, {1,2}:', all(CP[(k, ('4', 'X'))] == CP[(k, ('1', 'X'))] == CP[(k, ('1', '2'))] for k in ('up', 'down', 'lepton')),
    '; for the two diagonals {2,X}, {1,3}:', all(CP[(k, ('2', 'X'))] == CP[(k, ('1', '3'))] for k in ('up', 'down', 'lepton')))
say('  Diagonal J = side J with eps_s <-> eps_d:', {k: CP[(k, ('2', 'X'))] == sp.expand(CP[(k, ('4', 'X'))].subs({es: ed, ed: es}, simultaneous=True)) for k in ('up', 'down', 'lepton')},
    '; ... with also eps_s -> -eps_s or eps_d -> -eps_d:', {k: [CP[(k, ('2', 'X'))] == sp.expand(CP[(k, ('4', 'X'))].subs({es: s1 * ed, ed: s2 * es}, simultaneous=True)) for s1, s2 in ((1, 1), (-1, 1), (1, -1), (-1, -1))] for k in ('up', 'down', 'lepton')})
say('  lepton = down (same polynomial):', {''.join(J): CP[('lepton', J)] == CP[('down', J)] for J in (('4', 'X'), ('2', 'X'))})
# with the gauge state
for kind in ('down', 'lepton'):
    M, basis = H_of(kind, ('4', 'X'), gauge=True); P = cpoly(M)
    say(f'  with the gauge state kept, {kind} ({len(basis)} states), J = 4X: {P}')
    show_newton(sp.expand(P.subs({es: 3 * t_, ed: 2 * t_})), t_, 'small hopping (3, 2) t')
say(f'  [{time.time() - T0:.0f} s]')

# ---- 2b. integrating out the two marked places (up, J = 4X) ------------------------------------------------
say('\n=== 2b. Check by integrating out: up, J = 4X; heavy = the states at places 4 and X; light = places 1, 2, 3 ===')
M, basis = H_of('up', ('4', 'X'))
hv = [i for i, r in enumerate(basis) if places(r)[0] in ('4', 'X')]; lt = [i for i in range(len(basis)) if i not in hv]
Hll, Hlh, Hhh = M.extract(lt, lt), M.extract(lt, hv), M.extract(hv, hv)
Heff = (Hll - Hlh * Hhh.inv() * Hlh.T).applyfunc(sp.factor)
say('  light states:', [nm(basis[i]) for i in lt], '; heavy:', [nm(basis[i]) for i in hv])
say('  H_eff = H_ll - H_lh H_hh^-1 H_hl (at x = 0), exact:')
for i in range(6): say('     ', [Heff[i, j] for j in range(6)])
lead = Heff.applyfunc(lambda e: sp.series(e.subs({es: t_ * es, ed: t_ * ed}, simultaneous=True), t_, 0, 3).removeO())
say('  to second order in eps (t counts the order):')
for i in range(6): say('     ', [sp.factor(lead[i, j]) for j in range(6)])
Pe = sp.factor(Heff.charpoly(x_).as_expr());
say('  det(H_eff) =', sp.factor(Heff.det()), '; det of the full operator =', sp.factor(M.det()), '; det(H_hh) =', sp.factor(Hhh.det()))
LRe = Heff.extract([0, 1, 2], [3, 4, 5]) if all(TL[basis[i]].kind == 'Q' for i in lt[:3]) else None
if LRe is not None:
    say('  effective left-right block (places 1, 2, 3 of Q against 1, 2, 3 of u-bar):', LRe.tolist(), '; rank', LRe.rank(), '; det', sp.factor(LRe.det()))
    G = (LRe * LRe.T).applyfunc(sp.factor)
    say('     its mass^2 polynomial (hopping among light states dropped by hand):', sp.factor(G.charpoly(x_).as_expr()))
    say('     leading order in eps:', sp.factor(sp.series(sp.expand((LRe.subs({es: t_ * es, ed: t_ * ed}, simultaneous=True))[0, 0]), t_, 0, 3).removeO()), '(entry 1,1);',
        [[sp.factor(sp.series(e.subs({es: t_ * es, ed: t_ * ed}, simultaneous=True), t_, 0, 3).removeO()) for e in LRe.row(i)] for i in range(3)])

# ---- 3. the fixed factor: waves of the heavy states ------------------------------------------------------
say('\n=== 3. The wave of a heavy state: psi_light = (x - H_ll)^-1 H_lh psi_heavy at x = +-v; leading power of eps by place ===')
for xval, tag in ((v_, 'x = v'), (-v_, 'x = -v')):
    Wv = ((xval * sp.eye(6) - Hll).inv() * Hlh)
    say(f'  {tag}: rows = light states, columns = heavy states {[nm(basis[i]) for i in hv]}; entry: (power of eps, leading term)')
    for i in range(6):
        row = []
        for j in range(4):
            e = sp.cancel(Wv[i, j].subs({es: t_ * es, ed: t_ * ed}, simultaneous=True)); num, den = sp.fraction(e)
            if num == 0: row.append('0'); continue
            vn, ln = val_lead(num, t_); vd, ld = val_lead(den, t_)
            row.append(f'({vn - vd}, {sp.factor(ln / ld)})')
        say(f'     {nm(basis[lt[i]]):5s} (distance from 4: {dist(places(basis[lt[i]])[0], "4")}, from X: {dist(places(basis[lt[i]])[0], "X")}):', ' '.join(row))
say('  sides only (eps_d = 0), exact wave at x = E on the chain 1-2-3 driven from X (into place 1) and from 4 (into place 3):')
Es = sp.Symbol('E')
Hs = Hll.subs(ed, 0).extract([0, 1, 2], [0, 1, 2]); src = Hlh.subs(ed, 0).extract([0, 1, 2], list(range(4)))
Ws = ((Es * sp.eye(3) - Hs).inv() * src).applyfunc(sp.factor)
for i in range(3): say('     ', nm(basis[lt[i]]), [Ws[i, j] for j in range(4)])
say('  chain 1-2-3 alone, det(E - H) =', sp.factor((Es * sp.eye(3) - Hs).det()))
lam = sp.Symbol('lambda')
say('  on an endless chain the wave falls by lambda per step with eps_s (lambda + 1/lambda) = E: lambda = (E - sqrt(E^2 - 4 eps_s^2))/(2 eps_s); at E = v: lambda = eps_s/v + eps_s^3/v^3 + ... :', sp.series((1 - sp.sqrt(1 - 4 * t_ ** 2)) / (2 * t_), t_, 0, 6))
# band of the pentagon
Tq, bq = ad_on(phi_field({}, es, ed, JS), QU)[0], QU
say('\n  The hopping alone on the five Q states (the pentagon\'s circulant):', Tq.tolist())
say('  its characteristic polynomial:', sp.factor(Tq.charpoly(x_).as_expr(), extension=sp.sqrt(5)))
say('  band: x_k = 2 eps_s cos(2 pi k/5) + 2 eps_d cos(4 pi k/5): k = 0: 2(eps_s + eps_d); k = +-1: eps_s/phi - phi eps_d; k = +-2: -phi eps_s + eps_d/phi  (phi the golden ratio); a band value is zero at eps_d/eps_s = phi^-2 (k = +-1) or phi^2 (k = +-2)')
# ring-of-five amplitudes of the movers
say('\n  Ring-of-five amplitudes of the movers (bits g_t = <W^t a, theta>; a_(5,k)^2 = (4/900) |sum_t g_t zeta^(k t)|^2, zeta = exp(2 pi i/5)):')
c5 = {0: sp.Integer(1), 1: (sp.sqrt(5) - 1) / 4, 2: -(sp.sqrt(5) + 1) / 4, 3: -(sp.sqrt(5) + 1) / 4, 4: (sp.sqrt(5) - 1) / 4}
def amp5(r, k):
    g = tick.bits(r); S = [sum(g[t] for t in range(30) if t % 5 == j) for j in range(5)]
    return sp.nsimplify(sp.expand(sp.Rational(4, 900) * sum(S[i] * S[j] * c5[(k * (i - j)) % 5] for i in range(5) for j in range(5))))
amps = defaultdict(set)
for pq, m in MOV.items(): amps['side' if is_side(*pq) else 'diagonal'].add((amp5(m, 1), amp5(m, 2)))
for k, s in amps.items(): say(f'     {k} movers: (a_(5,1)^2, a_(5,2)^2) =', s)
(s1, s2), = amps['side']; (d1, d2), = amps['diagonal']
say('     ratio a_(5,1)^2 side/diagonal =', sp.nsimplify(sp.radsimp(s1 / d1)), '; a_(5,2)^2 side/diagonal =', sp.nsimplify(sp.radsimp(s2 / d2)), '; phi^2 =', sp.expand(PHI ** 2), '; so the ratio of amplitudes is', 'phi' if sp.simplify(s1 / d1 - PHI ** 2) == 0 else ('1/phi' if sp.simplify(s1 / d1 - PHI ** -2) == 0 else 'other'), '(first tone) and its inverse (second tone)')
say(f'  [{time.time() - T0:.0f} s]')

# ---- 4. with the mirrors ----------------------------------------------------------------------------------
say('\n=== 4. With the two lifted mirrors 1~4, 2~3 (run 1979): the same operator compressed to the kept sectors ===')
def rou(m, k): return sp.nsimplify(sp.cos(2 * sp.pi * sp.Rational(k, m)) + sp.I * sp.sin(2 * sp.pi * sp.Rational(k, m)))
LAMNAME = {sp.Integer(1): '1', sp.Integer(-1): '-1', sp.I: 'i', -sp.I: '-i'}
def lname(l): return LAMNAME.get(sp.nsimplify(l), str(l))
class Lift:
    def __init__(self, img): self.img = img
    def __mul__(self, o): return Lift({r: (c * self.img[w][0], self.img[w][1]) for r, (c, w) in o.img.items()})
    def __eq__(self, o): return self.img == o.img
    def apply(self, vec):
        out = defaultdict(int)
        for r, v in vec.items():
            c, w = self.img[r]; out[w] += c * v
        return dict(out)
def tits(beta):
    sb, nb, img = sgm(beta), neg(beta), {}
    for g in ROOTS:
        ip = inner(g, beta)
        if ip == 0: img[g] = (1, g)
        elif abs(ip) == 2: img[g] = (-sb, neg(g))
        elif ip == -1: img[g] = (eps(beta, g), add(g, beta))
        else: img[g] = (-sb * eps(nb, g), add(g, nb))
    return Lift(img)
def sector_basis(lifts, states):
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
                out.append((tuple(lname(rou(m, k)) for (_, m), k in zip(lifts, ks)), {x: sp.nsimplify(sp.expand(cf / nrm)) for x, cf in v.items()}))
    assert len(out) == len(states)
    return out
P1, P2 = ('1', '4'), ('2', '3')
n1, n2 = tits(MOV[P1]), tits(MOV[P2]); assert n1 * n2 == n2 * n1
two = [(n1, 4), (n2, 4)]
def gname(vec):
    ps = sorted(set(tuple(places(x)) for x in vec), key=lambda t: [IDX[q] for q in t])
    return (TL[next(iter(vec))].kind + ':') + ('(' + '~'.join(''.join(p) for p in ps) + ')' if len(ps) > 1 else ''.join(ps[0]))
def kset(s): return {(s, '1'), ('1', s), ('1', '1')}
def kept_vectors(kind, sl, sr):
    """left-type states (Q or e^c) kept in sector sl, the others in sector sr; here 'the others' are the OPPOSITES of run 1979's columns, so run 1979's (i, -i) is (i, i) here."""
    basis = MATTER[kind]; lk = 'Q' if kind != 'lepton' else 'e^c'
    left = [r for r in basis if TL[r].kind == lk]; right = [r for r in basis if TL[r].kind != lk]
    Lv = [(l, v) for l, v in sector_basis(two, left) if l in kset(sl)]
    Rv = [(l, v) for l, v in sector_basis(two, right) if l in kset(sr)]
    return basis, Lv, Rv
def compress(M, basis, vecs):
    bi = {r: i for i, r in enumerate(basis)}
    V = sp.zeros(len(basis), len(vecs))
    for j, (_, v) in enumerate(vecs):
        for r, c in v.items(): V[bi[r], j] = c
    return (V.H * M * V).applyfunc(lambda e: sp.factor(sp.expand(e))), V
y_ = sp.Symbol('y')
def m2poly(Mk, nl):
    LR = Mk.extract(list(range(nl)), list(range(nl, Mk.rows)))
    G = (LR * LR.H).applyfunc(lambda e: sp.expand(sp.simplify(e)))
    return sp.factor(G.charpoly(y_).as_expr()), LR
say('Amounts: a on the joining root of {1,4}, b on {2,3}, v on J (run 1979\'s three amounts), plus the hopping eps_s, eps_d.')
for sl, sr in (('i', 'i'), ('i', '-i')):
    basis, Lv, Rv = kept_vectors('up', sl, sr)
    M, _ = ad_on(phi_field({('4', 'X'): v_, P1: a_, P2: b_}, 0, 0, JS), basis)
    Mk, V = compress(M, basis, Lv + Rv); pol, LR = m2poly(Mk, len(Lv))
    f79 = sp.factor((y_ - b_ ** 2) * (y_ ** 2 - (a_ ** 2 + v_ ** 2) * y_ + v_ ** 4 / 4))
    say(f'  kept sectors (Q: {sl}; opposites of u^c: {sr}), no hopping, J = 4X: up mass^2 polynomial {pol}; equals run 1979\'s (y - b^2)(y^2 - (a^2 + v^2) y + v^4/4): {sp.expand(pol - f79) == 0}')
SL, SR = 'i', 'i'
KEEP = {}
for kind in ('up', 'down', 'lepton'):
    basis, Lv, Rv = kept_vectors(kind, SL, SR); KEEP[kind] = (basis, Lv, Rv)
    say(f'  {kind}: kept left states {[gname(v) for _, v in Lv]}; kept right states {[gname(v) for _, v in Rv]}')
# which hopping survives
basis, Lv, Rv = KEEP['up']
for pq in [('1', '4'), ('2', '3'), ('1', '2'), ('3', '4'), ('1', '3'), ('2', '4'), ('1', 'X'), ('4', 'X'), ('2', 'X'), ('3', 'X')]:
    phi = {MOV[pq]: SIG[MOV[pq]], MOV[pq[::-1]]: SIG[MOV[pq[::-1]]]}
    M, _ = ad_on(phi, basis); Mk, V = compress(M, basis, Lv + Rv)
    say(f'     hopping {pq[0]}-{pq[1]} ({"side" if is_side(*pq) else "diagonal"}) compressed to the kept up states: left block {Mk.extract([0, 1, 2], [0, 1, 2]).tolist()}, right block {Mk.extract([3, 4, 5], [3, 4, 5]).tolist()}, left-right zero: {Mk.extract([0, 1, 2], [3, 4, 5]).is_zero_matrix}')
MK = {}
for J in (('4', 'X'), ('2', 'X')):
    say(f'\n--- mirrors, J = {"".join(J)} ---')
    for kind in ('up', 'down', 'lepton'):
        basis, Lv, Rv = KEEP[kind]
        M, _ = ad_on(phi_field({J: v_, P1: a_, P2: b_}, es, ed, JS), basis)
        Mk, V = compress(M, basis, Lv + Rv); MK[(kind, J)] = (Mk, len(Lv))
        assert (Mk - Mk.H).applyfunc(sp.simplify).is_zero_matrix
        if kind == 'up':
            say('  compressed up operator (rows/cols: kept left then kept right):')
            for i in range(Mk.rows): say('     ', [Mk[i, j] for j in range(Mk.cols)])
        P = sp.factor(Mk.charpoly(x_).as_expr())
        say(f'  {kind} ({Mk.rows} kept states): det(x - H) = {P}')
        say(f'     no hopping: {sp.factor(P.subs({es: 0, ed: 0}))}')
        pol, LR = m2poly(Mk, len(Lv))
        say(f'     left-right block alone: has eps: {LR.has(es) or LR.has(ed)}; mass^2 polynomial {pol}')
        show_newton(sp.expand(P.subs({es: 3 * t_, ed: 2 * t_})), t_, 'small hopping (3, 2) t, amounts a, b, v fixed')
        show_newton(sp.expand(P.subs({a_: 3 * t_, b_: 2 * t_})), t_, 'small a = 3t, b = 2t; v and hopping fixed')
        show_newton(sp.expand(P.subs({a_: 3 * t_, b_: 2 * t_, es: 5 * t_, ed: 7 * t_})), t_, 'small a, b, eps_s, eps_d = (3, 2, 5, 7) t; v fixed')
        show_newton(sp.expand(P.subs({a_: 0, b_: 0, es: 5 * t_, ed: 7 * t_})), t_, 'a = b = 0; small hopping (5, 7) t; v fixed')
        show_newton(sp.expand(P.subs({a_: 3 * t_ ** 2, b_: 2 * t_, es: 0, ed: 0})), t_, 'no hopping; a = 3 t^2, b = 2 t (two different small amounts put in by hand)')
say(f'  [{time.time() - T0:.0f} s]')

# ---- 4b. mirrors, v and hopping only: integrate out the states v makes heavy ---------------------------------
say('\n=== 4b. Mirrors, a = b = 0 (v on J and hopping only): integrating out the states that v makes heavy; t counts the order in eps ===')
for J in (('4', 'X'), ('2', 'X')):
    for kind in ('up', 'down'):
        Mk, nl = MK[(kind, J)]; basis, Lv, Rv = KEEP[kind]; names = ['L ' + gname(v) for _, v in Lv] + ['R ' + gname(v) for _, v in Rv]
        M0 = Mk.subs({a_: 0, b_: 0}); H0 = M0.subs({es: 0, ed: 0})
        hv = [i for i in range(M0.rows) if any(H0[i, j] != 0 for j in range(M0.rows))]; lt = [i for i in range(M0.rows) if i not in hv]
        He = (M0.extract(lt, lt) - M0.extract(lt, hv) * M0.extract(hv, hv).inv() * M0.extract(hv, lt)).applyfunc(lambda e: sp.factor(sp.simplify(e)))
        say(f'  J = {"".join(J)}, {kind}: heavy {[names[i] for i in hv]}; light {[names[i] for i in lt]}')
        say('     H_eff (exact):', He.tolist())
        lead = He.applyfunc(lambda e: sp.factor(sp.series(e.subs({es: t_ * es, ed: t_ * ed}, simultaneous=True), t_, 0, 4).removeO()))
        say('     to third order:', lead.tolist())
        say('     det(x - H_eff) =', sp.factor(sp.simplify(He.charpoly(x_).as_expr())))
say(f'  [{time.time() - T0:.0f} s]')

# ---- 5. mixing ------------------------------------------------------------------------------------------
say('\n=== 5. Mixing: the mismatch of the up and the down bases on the kept quark doublet states (mirror case, J = 4X) ===')
WMr = [r for r in ROOTS if TL[r].kind == 'W' and TL[r].charge == -1]; assert len(WMr) == 1; wm = WMr[0]
basisU, LvU, RvU = KEEP['up']; basisD, LvD, RvD = KEEP['down']
LvD2 = []
for l, v in LvU:
    w = {add(wm, r): c * eps(wm, r) for r, c in v.items()}; assert all(TL[r].kind == 'Q' and TL[r].charge == Fr(-1, 3) for r in w); LvD2.append((l, w))
for J in (('4', 'X'), ('2', 'X')):
    MU, _ = ad_on(phi_field({J: v_, P1: a_, P2: b_}, es, ed, JS), basisU); MkU, _ = compress(MU, basisU, LvU + RvU)
    MD, _ = ad_on(phi_field({J: v_, P1: a_, P2: b_}, es, ed, JS), basisD); MkD, _ = compress(MD, basisD, LvD2 + RvD)
    LLu, LLd = MkU.extract([0, 1, 2], [0, 1, 2]), MkD.extract([0, 1, 2], [0, 1, 2])
    say(f'  J = {"".join(J)}: kept quark doublet states {[gname(v) for _, v in LvU]} (down members by the W lowering of the up members)')
    say('     hopping on the kept left states, up members:', LLu.tolist(), '; down members equal:', (LLu - LLd).applyfunc(sp.simplify).is_zero_matrix)
    Mu = MkU.extract([0, 1, 2], [3, 4, 5]); Md = MkD.extract([0, 1, 2], list(range(3, MkD.rows)))
    Gu = (Mu * Mu.H).applyfunc(lambda e: sp.factor(sp.expand(e))); Gd = (Md * Md.H).applyfunc(lambda e: sp.factor(sp.expand(e)))
    say('     M_u (kept Q x kept u-bar):', Mu.tolist()); say('     M_d (kept Q x kept d):', Md.tolist())
    say('     G_u = M_u M_u^+ :', Gu.tolist()); say('     G_d = M_d M_d^+ :', Gd.tolist())
    Cm = (Gu * Gd - Gd * Gu).applyfunc(lambda e: sp.simplify(sp.expand(e)))
    say('     [G_u, G_d] = 0:', Cm == sp.zeros(3, 3), '; [G_u, G_d] =', Cm.tolist())
    nzu = [(i, j) for i in range(3) for j in range(i + 1, 3) if Gu[i, j] != 0]; nzd = [(i, j) for i in range(3) for j in range(i + 1, 3) if Gd[i, j] != 0]
    say('     off-diagonal entries: G_u', nzu, '; G_d', nzd, '(the kept state outside this pair mixes with nothing)')
    (p, q), = set(nzu) | set(nzd)
    ph = Gu[p, q] / sp.sqrt(sp.expand(Gu[p, q] * sp.conjugate(Gu[p, q]))); ph = sp.simplify(ph.subs({a_: 1, b_: 1, v_: 1}))
    ou, od = sp.simplify(Gu[p, q] / ph), sp.simplify(Gd[p, q] / ph)
    Tu = sp.simplify(2 * ou / (Gu[p, p] - Gu[q, q])); Td = sp.simplify(2 * od / (Gd[p, p] - Gd[q, q]))
    T2 = sp.factor(sp.simplify((Tu - Td) / (1 + Tu * Td)))
    say(f'     one mixing angle, between kept states {gname(LvU[p][1])} and {gname(LvU[q][1])}: tan 2 theta_u = {Tu}, tan 2 theta_d = {Td}; mismatch: tan 2(theta_u - theta_d) = {T2}')
    sm = a_ if T2.has(a_) else b_
    say(f'        for {sm} >> v (v = t {sm}): tan 2 theta =', sp.series(T2.subs(v_, t_ * sm), t_, 0, 6), f'; for {sm} << v ({sm} = t v):', sp.series(1 / T2.subs(sm, t_ * v_), t_, 0, 4), '= 1/tan 2 theta (theta -> 45 degrees)')
say(f'  [{time.time() - T0:.0f} s]')

# ---- 6. neutral states ------------------------------------------------------------------------------------
say('\n=== 6. Neutral colourless states: ad(Phi) on the 40 root vectors and the 8 Cartan elements (48) ===')
import random
random.seed(1985)
for J in (('4', 'X'), ('2', 'X')):
    for tag, hs, hd, jv in (('v only', 0, 0, v_), ('hopping only', es, ed, 0), ('v and sides', es, 0, v_), ('v and diagonals', 0, ed, v_), ('v, sides and diagonals', es, ed, v_)):
        M, leak = ad_on(phi_field({J: jv} if jv != 0 else {}, hs, hd, JS), NEU, cartan=True); assert not leak
        rks = set()
        for _ in range(4):
            sub = {v_: sp.Rational(random.randint(2, 97), random.randint(2, 97)), es: sp.Rational(random.randint(2, 97), random.randint(2, 97)), ed: sp.Rational(random.randint(2, 97), random.randint(2, 97))}
            rks.add(qrank(M, sub))
        say(f'  J = {"".join(J)}, {tag}: rank at four random rational amounts {sorted(rks)} of 48: without a mass {48 - max(rks)}')
    M, _ = ad_on(phi_field({J: v_}, es, ed, JS), NEU, cartan=True)
    for tag, s, d in (('sides only', 1, 0), ('diagonals only', 0, 1), ('(3, 2)', 3, 2)):
        P = cpoly_raw(M.subs({es: s * t_, ed: d * t_, v_: 1}, simultaneous=True))
        show_newton(P, t_, f'J = {"".join(J)}, small hopping {tag} t, v = 1')
    show_newton(cpoly_raw(M.subs({es: 3, ed: 2, v_: t_}, simultaneous=True)), t_, f'J = {"".join(J)}, small v = t, eps = (3, 2)')
    Pn = sp.factor(cpoly_raw(M.subs({es: 3, ed: 2, v_: 7}, simultaneous=True)))
    say(f'  J = {"".join(J)}: characteristic polynomial on the 48 at (v, eps_s, eps_d) = (7, 3, 2), factored: {Pn}')
say(f'  [{time.time() - T0:.0f} s]')

# ---- 7. measured values, a guide only, read after the computation -------------------------------------------
say('\n=== 7. Measured values (A GUIDE ONLY; read from files in the repo after the computation; nothing fitted) ===')
import json, math
def pdg(f, pid):
    d = json.load(open(os.path.join(ROOT, f)))
    for p in d['summaries']['properties']:
        if p['pdgid'] == pid:
            pv = p['pdg_values'][0]; u = pv.get('unit'); return pv['value'] * (1000.0 if u == 'GeV' else 1.0)
D = 'sims/run1926/pdg/'
m = {'u': pdg(D + 'Q002.json', 'Q002M'), 'c': pdg(D + 'Q004.json', 'Q004M'), 't': pdg(D + 'Q007.json', 'Q007TP'), 'd': pdg(D + 'Q001.json', 'Q001M'), 's': pdg(D + 'Q003.json', 'Q003M'), 'b': pdg(D + 'Q005.json', 'Q005M'),
     'e': pdg(D + 'S003.json', 'S003M'), 'mu': pdg(D + 'S004.json', 'S004M'), 'tau': pdg(D + 'S035.json', 'S035M')}
say('  masses in MeV (sims/run1926/pdg; schemes differ: MS-bar 2 GeV for u, d, s; m(m) for c, b; direct for t; pole for leptons):', m)
ck = {'s12': 0.22517, 's23': 0.04189, 's13': 0.003763}
say('  mixing (notes/literature/pdg-ckm-2026.md): sin theta_12 = 0.22517, sin theta_23 = 0.04189, sin theta_13 = 0.003763')
lam0 = ck['s12']
say(f'  powers of one small ratio, taken as sin theta_12 = {lam0} (a choice of unit for the logarithm, not a fit): n = ln(ratio)/ln(lambda)')
for tag, (l, mi, h) in (('up', ('u', 'c', 't')), ('down', ('d', 's', 'b')), ('lepton', ('e', 'mu', 'tau'))):
    say(f'     {tag}: {mi}/{h} = {m[mi] / m[h]:.3e} -> n = {math.log(m[mi] / m[h]) / math.log(lam0):.2f};  {l}/{h} = {m[l] / m[h]:.3e} -> n = {math.log(m[l] / m[h]) / math.log(lam0):.2f}')
say(f'     mixing: s23 -> n = {math.log(ck["s23"]) / math.log(lam0):.2f}; s13 -> n = {math.log(ck["s13"]) / math.log(lam0):.2f}; s12 -> 1 by the choice')
say(f'\n[{time.time() - T0:.0f} s] done')
open(os.path.join(HERE, 'out.txt'), 'w').write('\n'.join(LOG) + '\n')
