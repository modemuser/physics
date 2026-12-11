"""Run 1994: is there an instance of the modem at E13 (and E14, with E12 and E15 as controls), and do generations at E14 pass through E13's?
Exact (integers, sympy rationals).  src/python/physics/ read-only.  Set-up copied from run 1989 (E_n = E8 + links, split basis).
c_n = the tick (standard order) then s_10 .. s_n: a Coxeter element of E_n."""
import sys; sys.dont_write_bytecode = True
from math import gcd, lcm
from functools import reduce
from itertools import product
from collections import Counter, defaultdict
from fractions import Fraction as Fr
import sympy as sp
import physics.spacetime as ST, physics.tick as Tk, physics.labels as Lb
from physics.e8 import ROOTS, CARTAN, THETA

x = sp.symbols('x')
def say(*a): print(*a); sys.stdout.flush()
R = [tuple(int(v) for v in r) for r in ROOTS]
C8 = sp.Matrix(CARTAN.tolist()); C8i = C8.inv()
STD = list(Tk.STANDARD_ORDER)
Wstd = sp.Matrix(Tk.tick_matrix(STD).tolist())
RING = ['1', '2', '3', '5']

def projections(W):
    I = sp.eye(8); Wp = [I]
    for _ in range(30): Wp.append(W * Wp[-1])
    assert Wp[30] == I
    P = {'1': sum(Wp[:30], sp.zeros(8)) / 30, '2': (I - Wp[15]) / 2, '3': (2 * I - Wp[10] - Wp[20]) / 3,
         '5': (4 * I - Wp[6] - Wp[12] - Wp[18] - Wp[24]) / 5}
    assert sum(P.values(), sp.zeros(8)) == I
    return P
PR = projections(Wstd)
def ringparts(e):
    """squared lengths of the parts of an E8 vector (column of 8) in the tick's rings 1, 2, 3, 5"""
    return [(PR[a] * e).dot(C8 * (PR[a] * e)) for a in RING]

def storey(n):
    k = n - 8
    C = sp.Matrix(ST.cartan(n)); L = ST.null_links(n)
    Bm = sp.zeros(n, n)
    for i in range(8): Bm[i, i] = 1
    for j in range(k):
        for i in range(n): Bm[i, 8 + j] = L[j][i]
    assert abs(Bm.det()) == 1
    G = Bm.T * C * Bm
    assert G[:8, :8] == C8 and G[:8, 8:].is_zero_matrix and G[8:, 8:] == sp.Matrix(k, k, lambda i, j: 0 if i == j else -1)
    Bi = Bm.inv()
    def refl(node):
        e = sp.zeros(n, 1); e[node - 1] = 1
        return Bi * (sp.eye(n) - e * (e.T * C)) * Bm
    Sx = {i: refl(i) for i in range(1, n + 1)}
    T = sp.eye(n)
    for i in STD + list(range(10, n + 1)): T = Sx[9 if i == 0 else i] * T
    assert T.T * G * T == G and T[:8, :8] == Wstd
    return dict(n=n, k=k, C=C, G=G, T=T, Ti=T.inv(), Bm=Bm, Bi=Bi)

def polyat(p, T):
    """p a sympy Poly in x; Horner on the matrix T"""
    M = sp.zeros(*T.shape)
    for c in p.all_coeffs(): M = M * T + c * sp.eye(T.shape[0])
    return M

def int_kernel(M):
    """Z-basis (saturated) of the kernel of an integer matrix M (rows = equations): column reduction with a unimodular U"""
    r, n = M.shape
    A = [[int(M[i, j]) for j in range(n)] for i in range(r)]
    U = [[int(i == j) for j in range(n)] for i in range(n)]
    col = 0
    for i in range(r):
        while True:
            nz = [j for j in range(col, n) if A[i][j] != 0]
            if len(nz) <= 1: break
            nz.sort(key=lambda j: abs(A[i][j])); p = nz[0]
            for j in nz[1:]:
                q = A[i][j] // A[i][p]
                for row in A: row[j] -= q * row[p]
                for row in U: row[j] -= q * row[p]
        nz = [j for j in range(col, n) if A[i][j] != 0]
        if nz:
            p = nz[0]
            if p != col:
                for row in A: row[col], row[p] = row[p], row[col]
                for row in U: row[col], row[p] = row[p], row[col]
            col += 1
    K = sp.Matrix([[U[i][j] for j in range(col, n)] for i in range(n)])
    assert (M * K).is_zero_matrix
    return K

def den(v):
    return reduce(lcm, [sp.Rational(a).q for a in v], 1)

def posdef(Gm):
    return all(Gm[:i, :i].det() > 0 for i in range(1, Gm.shape[0] + 1))

def short_basis(K, G, rng=3):
    """shortest vectors of the positive lattice with basis K (columns) by enumeration of coefficients in -rng..rng"""
    d = K.shape[1]; Gk = K.T * G * K
    best = None; mins = []
    Gl = [[int(Gk[i, j]) for j in range(d)] for i in range(d)]
    for co in product(range(-rng, rng + 1), repeat=d):
        if not any(co): continue
        nn = sum(co[i] * Gl[i][j] * co[j] for i in range(d) for j in range(d))
        if best is None or nn < best: best, mins = nn, [co]
        elif nn == best: mins.append(co)
    return best, mins

ST_ = {n: storey(n) for n in (9, 12, 13, 14, 15)}
CYC = {12: [3], 13: [2, 8], 14: [5], 15: [2, 3], 9: [2, 3, 5]}
ROOTCOL = {n: sp.Matrix([[r[i] for r in R] for i in range(8)] + [[0] * 240 for _ in range(n - 8)]) for n in ST_}   # n x 240

def cyclo_part(n):
    """for each cyclotomic factor Phi_m of c_n: projector, lattice basis, Gram"""
    s = ST_[n]; T, G = s['T'], s['G']
    chi = sp.Poly(T.charpoly(x).as_expr(), x)
    out = {}
    for m in CYC[n]:
        ph = sp.Poly(sp.cyclotomic_poly(m, x), x)
        q, rem = sp.div(chi, ph); assert rem.is_zero
        assert not sp.div(q, ph)[1].is_zero                       # simple factor
        v = sp.Poly(sp.invert(q.as_expr(), ph.as_expr(), x), x)
        P = polyat(v * q, T)
        assert P * P == P and P * T == T * P and P.rank() == ph.degree() and (G * P) == (G * P).T
        K = int_kernel(polyat(ph, T))
        assert K.shape[1] == ph.degree() and P * K == K
        out[m] = dict(P=P, K=K, Gk=K.T * G * K, deg=ph.degree(), q=q)
    return chi, out

say('RUN 1994.  c_n = tick (standard order 4,2,3,5,1,6,7,8,0) then s_10..s_n, on E_n = E8 + links (split basis; Gram diag(E8, 0 on / -1 off the diagonal)).')
say('<u, v> is E_n\'s form.  A root a of E8 is (a, 0).  The periodic part of g_t = <c^t a, x> is <c^t P a, x>, P the projector on the cyclotomic part.')

PART = {}
# =========================================================================================== STEP 1
say('\n================ STEP 1: an instance of the modem at E_n ================')
say('\n-- E9 (reference): the tick on E9 has polynomial', sp.factor(ST_[9]['T'].charpoly(x).as_expr()), ': a factor (x-1)^2, i.e. a fixed line AND a shear (the stack): the day sum f.')
for n in (12, 13, 14, 15):
    s = ST_[n]; T, Ti, G, k = s['T'], s['Ti'], s['G'], s['k']
    chi, part = cyclo_part(n); PART[n] = part
    say('\n==== E%d (%d links) ====' % (n, k))
    say('  polynomial of c_%d: %s' % (n, sp.factor(chi.as_expr())))
    rest = chi
    for m in part: rest = sp.div(rest, sp.Poly(sp.cyclotomic_poly(m, x), x))[0]
    say('  factor x - 1 present: %s (value of the polynomial at 1: %s).  The other factor (degree %d) has %d real root(s) above 1: the whole sequence <c^t a, x> grows.' % (
        chi.eval(1) == 0, chi.eval(1), rest.degree(), rest.count_roots(1, sp.oo)))
    A = ROOTCOL[n]
    # readers: lattice vectors
    readers = {'theta': sp.Matrix(list(THETA) + [0] * k)}
    for nd in range(9, n + 1):
        e = sp.zeros(n, 1); e[nd - 1] = 1; readers['node %d' % nd] = s['Bi'] * e
    for j in range(k):
        e = sp.zeros(n, 1); e[8 + j] = 1; readers['link %d' % (j + 1)] = e
    Ptot = sum((part[m]['P'] for m in part), sp.zeros(n))
    period = reduce(lcm, list(part))
    # whole sequence not periodic: check on theta reader, a = theta
    seq = []; Tt = sp.eye(n)
    for t in range(2 * period + 1):
        seq.append(int((readers['theta'].T * G * Tt * readers['theta'])[0])); Tt = T * Tt
    say('  whole sequence <c^t theta, theta>, t = 0..%d: %s  (whole numbers, not periodic)' % (2 * period, seq))
    for m in part:
        P, K, Gk, d = part[m]['P'], part[m]['K'], part[m]['Gk'], part[m]['deg']
        say('  -- the part of period %d (Phi_%d, dimension %d):' % (m, m, d))
        say('     lattice E%d cut ker Phi_%d(c): Gram %s, det %s, positive definite: %s' % (n, m, Gk.tolist(), Gk.det(), posdef(Gk)))
        Ke = K[:8, :]; Kl = K[8:, :]
        say('     E8 parts of its basis: rank %d; squared parts in the tick\'s rings (1, 2, 3, 5) of each: %s' % (Ke.rank(), [ringparts(Ke[:, j]) for j in range(d)]))
        say('     link parts of its basis (columns):', [list(Kl[:, j]) for j in range(d)])
        say('     meets E8 in dimension %d; meets the links\' space in dimension %d' % (d - Kl.rank(), d - Ke.rank()))
        PA = P * A                                                # projections of the 240 roots
        nz = sum(1 for j in range(240) if not PA[:, j].is_zero_matrix)
        norms = Counter((PA[:, j].T * G * PA[:, j])[0] for j in range(240))
        say('     E8 roots with a nonzero part in it: %d of 240; |P a|^2 over the roots (value: count): %s' % (nz, dict(sorted(norms.items()))))
        say('     denominators of P (lcm of its entries): %d' % den(list(P)))
        # readers on the lattice (theta, nodes, links): periodic part
        for nm, xr in readers.items():
            Px = P * xr
            rows = []; v = Px
            for t in range(m):
                rows.append((v.T * G * A))            # <a, c^-t P x> = <c^t P a, x>
                v = Ti * v
            M = sp.Matrix.vstack(*rows)                # m x 240
            D = den(list(M)); steady = (sp.ones(1, m) * M)
            ms = [sum(M[t, j] ** 2 for t in range(m)) / m for j in range(240)]
            X = (Px.T * G * Px)[0]; Xt = (Px.T * G * T * Px)[0]
            if m == 2: rule = [PA[:, j].dot(G * PA[:, j]) * X for j in range(240)]
            elif d == 2: rule = [PA[:, j].dot(G * PA[:, j]) * X / 2 for j in range(240)]
            elif m == 8: rule = [PA[:, j].dot(G * PA[:, j]) * X / 4 + PA[:, j].dot(G * T * PA[:, j]) * Xt / 2 for j in range(240)]
            elif m == 5:
                Dx = (Px.T * G * (4 * T + sp.eye(n)) * Px)[0]
                rule = [PA[:, j].dot(G * PA[:, j]) * X / 4 + PA[:, j].dot(G * (4 * T + sp.eye(n)) * PA[:, j]) * Dx / 20 for j in range(240)]
            say('     reader %-8s: |P x|^2 = %-8s <Px, c Px> = %-7s periodic part on the 240 roots: whole numbers: %s (common denominator %d); sum over the period zero for every root: %s; mean square = rule: %s; mean square values: %s' % (
                nm, X, Xt, D == 1, D, steady.is_zero_matrix, ms == rule, sorted(set(ms))[:6] + (['..'] if len(set(ms)) > 6 else [])))
        # readers in the pocket lattice
        best, mins = short_basis(K, G)
        say('     shortest vectors of the lattice: squared length %s, %d of them (coefficients up to 3)' % (best, len(mins)))
        x0 = K * sp.Matrix(mins[0])
        orb = [x0]
        for t in range(1, m): orb.append(Ti * orb[-1])
        assert Ti * orb[-1] == x0
        co = sp.Matrix.hstack(*[K.solve(o) if False else (K.T * K).inv() * K.T * o for o in orb[:d]])
        say('     generator x0 = %s; its turns c^-t x0, t < %d, span the lattice with index %s; orbit of x0 under c has %d vectors, holds all shortest: %s' % (
            list(x0), d, abs(co.det()), len(set(tuple(o) for o in orb)), set(tuple(K * sp.Matrix(c)) for c in mins) <= set(tuple(o) for o in orb) | set(tuple(-o) for o in orb)))
        Mb = sp.Matrix.vstack(*[(o.T * G * A) for o in orb])       # m x 240 whole bits g_t(a) = <c^t a, x0>
        assert den(list(Mb)) == 1
        # direct check on the unprojected sequence, t up to 2m
        Tt = sp.eye(n); ok = True
        for t in range(2 * m):
            ok &= ((x0.T * G * Tt * A) == Mb[t % m, :]); Tt = T * Tt
        say('     reader x0 (in the lattice): <c^t a, x0> itself (no projection) is whole and periodic with period %d for all 240 roots: %s' % (m, ok))
        if m % 2 == 0: say('       g_(t+%d) = -g_t: %s' % (m // 2, all(Mb[t + m // 2, :] == -Mb[t, :] for t in range(m // 2))))
        say('       sum over the period (the day sum) is 0 for every root: %s  => the day vector sum_t c^-t x0 = %s, norm 0: no steady part' % ((sp.ones(1, m) * Mb).is_zero_matrix, list(sum(orb, sp.zeros(n, 1)))))
        X = (x0.T * G * x0)[0]; Xt = (x0.T * G * T * x0)[0]
        ms = [sum(Mb[t, j] ** 2 for t in range(m)) / sp.Integer(m) for j in range(240)]
        if m == 8:
            rule = [PA[:, j].dot(G * PA[:, j]) * X / 4 + PA[:, j].dot(G * T * PA[:, j]) * Xt / 2 for j in range(240)]
            say('       energy rule: mean_t g_t^2 = |P a|^2 |x0|^2 / 4 + <Pa, c Pa> <x0, c x0> / 2  (|x0|^2 = %s, <x0, c x0> = %s): holds on all 240: %s' % (X, Xt, ms == rule))
        cls = Counter()
        for j in range(240):
            w = [int(Mb[t, j]) for t in range(m)]
            cls[(sum(1 for v in w if v == 0), sum(1 for v in w if v > 0), sum(1 for v in w if v < 0), max(abs(v) for v in w), ms[j])] += 1
        say('       classes of roots by (empty ticks, +bits, -bits, largest |bit|, mean square): count')
        for kk in sorted(cls): say('         ', kk, ':', cls[kk])
        # links and link roots as the thing read
        srcs = {}
        for j in range(k):
            e = sp.zeros(n, 1); e[8 + j] = 1; srcs['link %d' % (j + 1)] = e
        for nd in range(9, n + 1):
            e = sp.zeros(n, 1); e[nd - 1] = 1; srcs['node %d' % nd] = s['Bi'] * e
        say('       the links and the added nodes read by x0 (bits t = 0..%d):' % (m - 1), {nm: [int((o.T * G * v)[0]) for o in orb] for nm, v in srcs.items()})
        part[m].update(x0=x0, orb=orb, Mb=Mb, PA=PA)

# =========================================================================================== STEP 2
say('\n================ STEP 2: what E13\'s part of period 8 reads of an E8 root ================')
s = ST_[13]; T, Ti, G = s['T'], s['Ti'], s['G']
p8 = PART[13][8]; orb = p8['orb']; Mb = p8['Mb']
E = [o[:8, :] for o in orb[:4]]                                  # the four forms: g_t(a) = <a, E_t>_E8
say('the four independent bits g_0..g_3 of a root are g_t(a) = <a, e_t> with e_t the E8 part of c^-t x0:')
for t, e in enumerate(E): say('   e_%d = %s  |e_t|^2 = %s  ring parts (1,2,3,5): %s' % (t, list(e), e.dot(C8 * e), ringparts(e)))
Emat = sp.Matrix.hstack(*E)
say('   rank of (e_0..e_3):', Emat.rank(), '; pairings <e_t, alpha_k>, k = 1..8 (rows t):', [[int((e.T * C8)[0, kk]) for kk in range(8)] for e in E], '; <e_t, theta>:', [int(e.dot(C8 * sp.Matrix(THETA))) for e in E])
# older labels: forms Y, T3, p1, p3, B-L, c6, c7, c8
old = {r: Lb.old_label(r) for r in R}; tfl = {r: Lb.tick_frame_label(r) for r in R}
matter = [r for r in R if old[r].generation is not None]
def BLk(l):
    kd = l.kind; sg = -1 if kd.startswith('-') else 1; kd = kd.lstrip('-')
    base = {'u': Fr(1, 3), 'd': Fr(1, 3), 'u^c': Fr(-1, 3), 'd^c': Fr(-1, 3), 'e': -1, 'nu': -1, 'e^c': 1, 'nu^c': 1}.get(kd)
    return None if base is None else sg * base
cols = sp.symbols('x1:9')
solB = list(sp.linsolve((sp.Matrix([list(r) for r in matter]), sp.Matrix([sp.Rational(BLk(old[r]).numerator, BLk(old[r]).denominator) for r in matter])), list(cols)))
rowBL = list(solB[0])
rowY = [0] * 8; rowY[4] = 1; rowY[3] = sp.Rational(-5, 6)
def unit(i): v = [0] * 8; v[i] = 1; return v
FUN = sp.Matrix([rowY, list(C8[1, :] / 2), list(C8[0, :]), list(C8[2, :]), rowBL, unit(5), unit(6), unit(7)])
FN = ['Y', 'T3', 'p1', 'p3', 'B-L', 'c6', 'c7', 'c8']
assert FUN.rank() == 8
say('older labels: every form on E8 is a combination of (Y, T3, p1, p3, B-L, c6, c7, c8) (independent; c6, c7, c8 give the generation).  g_t = sum coefficient x label:')
for t, e in enumerate(E):
    row = (e.T * C8)                                             # g(a) = row . a
    co = FUN.T.solve(row.T)
    say('   g_%d = ' % t + ' + '.join('(%s) %s' % (co[i], FN[i]) for i in range(8) if co[i] != 0))
A3 = sp.Matrix.hstack(sp.Matrix(unit(6)), sp.Matrix(unit(7)), sp.Matrix(THETA))
say('   the roots between older generations are alpha_7, alpha_8, theta.  <e_t, alpha_7>, <e_t, alpha_8>, <e_t, theta> (rows t):', [[int(e.dot(C8 * A3[:, j])) for j in range(3)] for e in E])
PA3 = A3 * (A3.T * C8 * A3).inv() * A3.T * C8
say('   squared length of e_t: in the generation chain (alpha_7, alpha_8, theta) / in its complement D5:', [((PA3 * e).dot(C8 * PA3 * e), ((sp.eye(8) - PA3) * e).dot(C8 * (sp.eye(8) - PA3) * e)) for e in E])
idx = {r: j for j, r in enumerate(R)}
def bits(r): return tuple(int(Mb[t, idx[r]]) for t in range(4))
def en(r): return sum(v * v for v in bits(r))
def funcof(rs, key):
    d = defaultdict(set)
    for r in rs: d[key(r)].add(bits(r))
    return all(len(v) == 1 for v in d.values())
say('   on the 128 matter roots, the four bits are a function of: kind alone: %s; generation alone: %s; (kind, colour, T3): %s; (kind, colour, T3, generation): %s' % (
    funcof(matter, lambda r: old[r].kind), funcof(matter, lambda r: old[r].generation), funcof(matter, lambda r: (old[r].kind, old[r].colour, old[r].T3)),
    funcof(matter, lambda r: (old[r].kind, old[r].colour, old[r].T3, old[r].generation))))
say('   older labels, bits (g_0..g_3) and energy sum g_t^2 by kind and generation 1, 2, 3, 4 (quarks: the colour with the first listed (p1, p3)):')
for kd in ['e', 'nu', 'e^c', 'nu^c', 'd', 'd^c', 'u', 'u^c']:
    rs = [r for r in matter if old[r].kind == kd]
    c0 = sorted(set(old[r].colour for r in rs))[0]
    line = []
    for g in (1, 2, 3, 4):
        rr = [r for r in rs if old[r].generation == g and old[r].colour == c0]
        assert len(rr) == 1
        line.append('gen %d: %s E=%d' % (g, bits(rr[0]), en(rr[0])))
    say('      %-5s colour %s: ' % (kd, c0) + ' | '.join(line))
say('   differences between kinds, generation by generation (same for every generation means: linear in the charges only):')
for ka, kb in (('e', 'd'), ('e^c', 'd^c'), ('nu', 'u'), ('e', 'nu'), ('d', 'u')):
    ds = []
    for g in (1, 2, 3, 4):
        ra = [r for r in matter if old[r].kind == ka and old[r].generation == g]
        rb = [r for r in matter if old[r].kind == kb and old[r].generation == g]
        ds.append(sorted(set(tuple(a - b for a, b in zip(bits(p), bits(q))) for p in ra for q in rb)))
    say('      %s - %s: gen 1: %s; identical sets in all four generations: %s' % (ka, kb, ds[0], all(d == ds[0] for d in ds)))
say('   differences between generations of one kind: gen 2 - gen 1, gen 3 - gen 2, gen 4 - gen 3 (same colour), for e:',
    [tuple(a - b for a, b in zip(bits([r for r in matter if old[r].kind == 'e' and old[r].generation == g + 1][0]), bits([r for r in matter if old[r].kind == 'e' and old[r].generation == g][0]))) for g in (1, 2, 3)],
    '= the bits of alpha_7, alpha_8, -theta - ..: bits of alpha_7:', tuple(int(e.dot(C8 * sp.Matrix(unit(6)))) for e in E), 'alpha_8:', tuple(int(e.dot(C8 * sp.Matrix(unit(7)))) for e in E))
enold = defaultdict(set)
for r in matter: enold[(old[r].kind.lstrip('-'), abs(old[r].generation))].add(en(r))
say('   energies sum_t g_t^2 (t < 4) by (kind, generation), all colours:', {k_: sorted(v) for k_, v in sorted(enold.items())})

# tick's own labels
PN = {0: '1', 1: '2', 2: '3', 3: '4', 4: 'X'}
def places(r):
    l = tfl[r].generation
    if l is None: return '-'
    if l[0] == '1': return PN[l[1]] + ('+' if l[2] > 0 else '-')
    if l[0] == '2': return ''.join(PN[i] for i in sorted(l[1])) + ('+' if l[2] > 0 else '-')
    return 'r' + PN[l[1]] + PN[l[2]]
say('tick\'s own labels: the bits are a function of (kind, colour, T3): %s; of the place alone: %s; of (kind, colour, T3, place): %s' % (
    funcof(R, lambda r: (tfl[r].kind, tfl[r].colour, tfl[r].T3)), funcof(R, places), funcof(R, lambda r: (tfl[r].kind, tfl[r].colour, tfl[r].T3, places(r)))))
say('   ring parts above: a form with no part in the ring of five would be blind to the place.  Table (first root of each kind and place; T3 and colour the first listed):')
for kd in ['e^c', 'u^c', 'Q', 'L', 'd^c']:
    rs = [r for r in R if tfl[r].kind == kd]
    key0 = sorted(set((str(tfl[r].colour), tfl[r].T3) for r in rs))[0]
    rs = [r for r in rs if (str(tfl[r].colour), tfl[r].T3) == key0]
    byp = defaultdict(list)
    for r in rs: byp[places(r)].append(r)
    say('      %-4s (colour, T3) = %s: ' % (kd, key0) + ' | '.join('%s: %s E=%d' % (p, bits(byp[p][0]), en(byp[p][0])) + ('' if len(byp[p]) == 1 else ' (+%d more)' % (len(byp[p]) - 1)) for p in sorted(byp)))
entick = defaultdict(set)
for r in R: entick[(tfl[r].kind, places(r))].add(en(r))
say('   energies by (kind, place) for e^c, u^c:', {k_: sorted(v) for k_, v in sorted(entick.items()) if k_[0] in ('e^c', 'u^c')})
# the Phi_2 line of E13
p2 = PART[13][2]; u2 = p2['x0']; e2 = u2[:8, :]
row = (e2.T * C8); co = FUN.T.solve(row.T)
say('the part of period 2 at E13: reader u = %s (c u = -u, |u|^2 = %s); E8 part ring parts (1,2,3,5): %s; bit = +-<a, e(u)> = ' % (list(u2), (u2.T * G * u2)[0], ringparts(e2)) + ' + '.join('(%s) %s' % (co[i], FN[i]) for i in range(8) if co[i] != 0))
say('   values of <a, e(u)> on the roots (value: count):', dict(sorted(Counter(int(p2['Mb'][0, j]) for j in range(240)).items())),
    '; function of the tick\'s (kind, colour, T3): %s; of older (kind, colour, T3): %s' % (
        all(len(set(int(p2['Mb'][0, idx[r]]) for r in R if (tfl[r].kind, tfl[r].colour, tfl[r].T3) == key)) == 1 for key in set((tfl[r].kind, tfl[r].colour, tfl[r].T3) for r in R)),
        all(len(set(int(p2['Mb'][0, idx[r]]) for r in matter if (old[r].kind, old[r].colour, old[r].T3) == key)) == 1 for key in set((old[r].kind, old[r].colour, old[r].T3) for r in matter))))

# =========================================================================================== STEP 3
say('\n================ STEP 3: E14 through E13 ================')
s14 = ST_[14]; T14, G14 = s14['T'], s14['G']; s13 = ST_[13]
def embed(v13):
    r = list(s13['Bm'] * v13) + [0]
    return s14['Bi'] * sp.Matrix(r)
chk = embed(sp.Matrix([1] * 13))
say('inclusion E13 in E14 in the split bases: (e, c_1..c_5) -> (e, c_1..c_5, 0):', all(embed(sp.eye(13)[:, j]) == sp.Matrix(list(sp.eye(13)[:, j]) + [0]) for j in range(13)))
p5 = PART[14][5]; K5 = p5['K']; G5 = p5['Gk']
say('E14, the part of period 5: E8 parts of its basis lie purely in the tick\'s ring of five (run 1989, rule 2): %s  [reproduced]' % all(ringparts(K5[:8, j])[:3] == [0, 0, 0] and ringparts(K5[:8, j])[3] != 0 for j in range(4)))
K8 = sp.Matrix.hstack(*[embed(PART[13][8]['K'][:, j]) for j in range(4)]); K2 = embed(PART[13][2]['K'][:, 0])
G8 = K8.T * G14 * K8
X58 = K5.T * G14 * K8; X52 = K5.T * G14 * K2; X82 = K8.T * G14 * K2
say('Gram of E13\'s period-8 lattice (basis K8):', G8.tolist(), ' of E14\'s period-5 lattice (basis K5):', G5.tolist())
say('cross Gram <K5_i, K8_j>:', X58.tolist(), ' rank', X58.rank(), '; <K5_i, u2>:', list(X52), '; <K8_i, u2> (inside E13, must be 0):', list(X82))
say('the two spaces: dimension of the sum %d (of 8): they meet in dimension %d; E13\'s period-8 space kept by c_14: %s; E14\'s period-5 space inside E13 (sixth link coordinate 0): %s, sixth-link coordinates: %s' % (
    sp.Matrix.hstack(K5, K8).rank(), 8 - sp.Matrix.hstack(K5, K8).rank(), sp.Matrix.hstack(K8, T14 * K8).rank() == 4, K5[13, :].is_zero_matrix, list(K5[13, :])))
Mcos = G5.inv() * X58 * G8.inv() * X58.T
say('squared cosines of the principal angles between the two 4-spaces: roots of', sp.factor(Mcos.charpoly(x).as_expr()))
for rt in sp.Poly(Mcos.charpoly(x).as_expr(), x).real_roots(): say('     ', rt, '=', sp.N(rt, 8), ' (digits for the eye only)')
Mc2 = (X52.T * G5.inv() * X52)[0] / (K2.T * G14 * K2)[0]
say('squared cosine between E13\'s period-2 line and E14\'s period-5 space:', Mc2)
# projectors in E14
P5 = p5['P']
Pi8 = K8 * G8.inv() * K8.T * G14                                 # orthogonal projector of E14 on E13's period-8 space
assert Pi8 * Pi8 == Pi8
A14 = ROOTCOL[14]
a5 = P5 * A14; a85 = P5 * Pi8 * A14
n5 = [a5[:, j].dot(G14 * a5[:, j]) for j in range(240)]; n85 = [a85[:, j].dot(G14 * a85[:, j]) for j in range(240)]
n8 = [(Pi8 * A14)[:, j].dot(G14 * (Pi8 * A14)[:, j]) for j in range(240)]
assert Pi8 * A14 == sp.Matrix.vstack(PART[13][8]['PA'], sp.zeros(1, 240))
say('|P5 a|^2 over the 240 roots (value: count):', dict(sorted(Counter(n5).items())))
say('|P5 Pi8 a|^2 (first E13\'s period-8 part, then E14\'s ring of five) (value: count):', dict(sorted(Counter(n85).items())))
y0 = p5['x0']; orb5 = p5['orb']
h5 = sp.Matrix.vstack(*[(o.T * G14 * A14) for o in orb5])       # 5 x 240, direct
h85 = sp.Matrix.vstack(*[(o.T * G14 * Pi8 * A14) for o in orb5])
say('reader y0 of E14\'s period-5 lattice: y0 = %s; direct bits <c^t a, y0> whole: %s; through E13 <c_14^t Pi8 a, y0>: whole: %s (common denominator %d)' % (list(y0), den(list(h5)) == 1, den(list(h85)) == 1, den(list(h85))))
def tab(key, rs, title, kinds, kindof):
    say(title)
    for kd in kinds:
        d = defaultdict(lambda: [set(), set(), set()])
        for r in rs:
            if kindof(r) != kd: continue
            j = idx[r]; d[key(r)][0].add(n5[j]); d[key(r)][1].add(n85[j]); d[key(r)][2].add(n8[j])
        say('   %-5s ' % kd + ' | '.join('%s: |P5 a|^2 %s, |Pi8 a|^2 %s, |P5 Pi8 a|^2 %s' % (kk, sorted(v[0]), sorted(v[2]), sorted(v[1])) for kk, v in sorted(d.items(), key=lambda z: str(z[0]))))
tab(places, R, 'tick\'s own labels, by kind and place (sets over colour and T3):', ['e^c', 'u^c', 'Q', 'L', 'd^c'], lambda r: tfl[r].kind)
tab(lambda r: abs(old[r].generation), matter, 'older labels, by kind and generation (sets over colour and sign):', ['e', 'nu', 'e^c', 'nu^c', 'd', 'd^c', 'u', 'u^c'], lambda r: old[r].kind.lstrip('-'))
# spread through E13 over three places for single-place kinds (e^c: 5 roots, one per place)
for kd in ('e^c', 'u^c'):
    rs = [r for r in R if tfl[r].kind == kd]
    vals = defaultdict(set)
    for r in rs: vals[places(r)].add(n85[idx[r]])
    allv = sorted(set(v for s_ in vals.values() for v in s_))
    say('   %s: |P5 Pi8 a|^2 by place: %s ; largest / smallest nonzero = %s' % (kd, {p: sorted(v) for p, v in sorted(vals.items())}, (max(allv) / min(v for v in allv if v != 0)) if any(v != 0 for v in allv) else 'all zero'))
# does the composed reading still turn with the place?  Z-like check: h85(W a) against shift of h85(a)
Wroot = {r: tuple(int(v) for v in (Wstd * sp.Matrix(r))) for r in R}
sh_direct = all(tuple(h5[(t + 1) % 5, idx[r]] for t in range(5)) == tuple(h5[t, idx[Wroot[r]]] for t in range(5)) for r in R)
sh_thru = all(tuple(h85[(t + 1) % 5, idx[r]] for t in range(5)) == tuple(h85[t, idx[Wroot[r]]] for t in range(5)) for r in R)
say('the ring of five as a clock on the places: direct bits obey h_t(W a) = h_(t+1)(a): %s; through E13: %s' % (sh_direct, sh_thru))
say('direct bits of e^c by place:', {places(r): tuple(int(h5[t, idx[r]]) for t in range(5)) for r in R if tfl[r].kind == 'e^c'})
say('through E13, bits of e^c by place:', {places(r): tuple(h85[t, idx[r]] for t in range(5)) for r in R if tfl[r].kind == 'e^c'})
# E13's own bits of e^c by place, for comparison
say('E13\'s own period-8 bits (g_0..g_3) of e^c by place:', {places(r): bits(r) for r in R if tfl[r].kind == 'e^c'})
say('\ndone.')

# ---- added after the first pass (one round; identification only): the roots E13's period-8 part does not see
say('\n================ ADDED: the six roots with no period-8 part at E13 ================')
PA8 = PART[13][8]['PA']
blind = [r for r in R if PA8[:, idx[r]].is_zero_matrix]
say('roots a with P8 a = 0:', blind)
say('   older labels:', [(old[r].kind, old[r].generation, old[r].colour) for r in blind])
say('   tick\'s labels:', [(tfl[r].kind, places(r), str(tfl[r].colour), str(tfl[r].T3)) for r in blind])
Bl = sp.Matrix([list(r) for r in blind]).T
say('   they span dimension %d; Gram of three of them that are not opposite: %s' % (Bl.rank(), (Bl[:, [0, 1, 2]].T * C8 * Bl[:, [0, 1, 2]]).tolist()))
say('   by hand: the value of E_n\'s polynomial at x = 1 is 9 - n (checked here: E12 -3, E13 -4, E14 -5, E15 -6): no fixed line above E9, so no steady part at any return.')
say('   pulses on the added nodes at E13: node 9+j read by x0 is node 9\'s word shifted j ticks:', all(
    [int((o.T * G * (s['Bi'] * sp.Matrix([int(i == 8 + j) for i in range(13)])))[0]) for o in orb] == [( [0, 0, 1, -1, 0, 0, -1, 1][(t - j) % 8]) for t in range(8)] for j in range(5)))
