"""Run 1989: storey by storey, which ring of the tick feeds the links that the storey adds?  Exact (integers, Fractions, sympy). src/python/physics/ read-only."""
import sys; sys.dont_write_bytecode = True
from fractions import Fraction as Fr
from math import gcd, lcm
from collections import Counter, defaultdict
import numpy as np, sympy as sp
import physics.spacetime as ST, physics.tick as Tk, physics.frame as Fm, physics.labels as Lb
from physics.e8 import ROOTS, CARTAN, THETA, inner

x = sp.symbols('x')
R = list(ROOTS)
C8 = sp.Matrix(CARTAN.tolist()); C8i = C8.inv()
RING = ['1', '2', '3', '5']
PHI = {'1': x - 1, '2': x + 1, '3': x**2 + x + 1, '5': x**4 + x**3 + x**2 + x + 1}
STD, LIT = list(Tk.STANDARD_ORDER), list(Tk.LITERAL_ORDER)       # node 0 = the affine node = node 9 of E_n
def say(*a): print(*a); sys.stdout.flush()

def projections(W):
    """the four rational projections of CRY-1633 for a tick matrix W (sympy 8x8)"""
    I = sp.eye(8); Wp = [I]
    for _ in range(30): Wp.append(W * Wp[-1])
    assert Wp[30] == I
    P = {'1': sum(Wp[:30], sp.zeros(8)) / 30, '2': (I - Wp[15]) / 2, '3': (2 * I - Wp[10] - Wp[20]) / 3,
         '5': (4 * I - Wp[6] - Wp[12] - Wp[18] - Wp[24]) / 5}
    assert sum(P.values(), sp.zeros(8)) == I and all(P[a] * P[a] == P[a] for a in P) and all((P[a] * P[b]).is_zero_matrix for a in P for b in P if a != b)
    assert [P[a].rank() for a in RING] == [1, 1, 2, 4]
    return P

Wstd = sp.Matrix(Tk.tick_matrix(STD).tolist()); Wlit = sp.Matrix(Tk.tick_matrix(LIT).tolist())
Pstd, Plit = projections(Wstd), projections(Wlit)
say('0. tick W (standard order, applied 4,2,3,5,1,6,7,8,0): char poly', sp.factor(Wstd.charpoly(x).as_expr()), '; literal order the same:', sp.factor(Wlit.charpoly(x).as_expr()) == sp.factor(Wstd.charpoly(x).as_expr()))
theta = sp.Matrix(THETA)
say('   |30 P_k theta|^2 (k = 1, 2, 3, 5), standard:', [(30 * Pstd[a] * theta).dot(C8 * (30 * Pstd[a] * theta)) for a in RING], ' literal:', [(30 * Plit[a] * theta).dot(C8 * (30 * Plit[a] * theta)) for a in RING])

def ringparts(row, P):
    """a linear form on E8 (row of 8 numbers: value = row . e) as the vector v = C^-1 row^T; squared lengths of P_k v, k = 1, 2, 3, 5"""
    v = C8i * sp.Matrix(row)
    return [sp.nsimplify((P[a] * v).dot(C8 * (P[a] * v))) for a in RING]

def ring_content(rows, P):
    """rows: forms (as rows).  returns dim, [rank of projection on ring k], [dim of span cut ring k] for the span and for the kernel"""
    if not rows: return 0, [0] * 4, [0] * 4, [1, 1, 2, 4]
    V = sp.Matrix([list(C8i * sp.Matrix(r)) for r in rows]).T          # columns = vectors
    d = V.rank()
    proj = [(P[a] * V).rank() for a in RING]
    # span cut ring k = dim span + dim ring - dim (span + ring)
    cut = []
    for a in RING:
        Rk = P[a].columnspace(); M = V.row_join(sp.Matrix.hstack(*Rk)); cut.append(d + len(Rk) - M.rank())
    ker = [dk - p for dk, p in zip([1, 1, 2, 4], proj)]                # kernel (orthogonal complement) cut ring k
    return d, proj, cut, ker

# ---------------------------------------------------------------- 1. set-up at each storey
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
    def refl(node):            # reflection in simple root 'node' (1..n), in the split basis (E8 part, link coordinates)
        e = sp.zeros(n, 1); e[node - 1] = 1
        S = sp.eye(n) - e * (e.T * C)
        return Bi * S * Bm
    Sx = {i: refl(i) for i in range(1, n + 1)}
    def word(order):           # first listed applied first; node 0 means node 9
        M = sp.eye(n)
        for i in order: M = Sx[9 if i == 0 else i] * M
        return M
    return dict(n=n, k=k, C=C, G=G, Sx=Sx, word=word, Bm=Bm)

def blocks(T):
    return T[:8, :8], T[:8, 8:], T[8:, :8], T[8:, 8:]

def mpow(T, m):
    Rm = sp.eye(T.shape[0]); B = T
    while m:
        if m & 1: Rm = Rm * B
        B = B * B; m >>= 1
    return Rm

say('\n1. set-up: E_n = E8 + links (unimodular change of basis, Gram = diag(E8, 0 on the diagonal and -1 off it) checked for n = 9..18).')
ST_ = {n: storey(n) for n in list(range(9, 17)) + [18]}
s = ST_[12]
say('   in the split basis (E8 part e, link coordinates c_1..c_k):')
say('   s_9 (the affine node; a_9 = -n_1 - theta): E8 -> E8 block = s_theta:', s['Sx'][9][:8, :8] == sp.eye(8) - theta * (theta.T * C8),
    '; links -> E8 block columns:', [list(s['Sx'][9][:8, 8 + j]) for j in range(4)], ' (theta =', list(THETA), ')')
say('   s_9: E8 -> links block (rows = links):', [list(s['Sx'][9][8 + j, :8]) for j in range(4)], ' = -<e, theta> on link 1 only:', list(s['Sx'][9][8, :8]) == list(-(theta.T * C8)))
say('   s_9: links -> links block:', s['Sx'][9][8:, 8:].tolist())
for nd in (10, 11, 12):
    say('   s_%d: E8 untouched:' % nd, s['Sx'][nd][:8, :8] == sp.eye(8) and s['Sx'][nd][:8, 8:].is_zero_matrix and s['Sx'][nd][8:, :8].is_zero_matrix, '; on the links:', s['Sx'][nd][8:, 8:].tolist())
say('   so: s_10..s_n are the transpositions of neighbouring links (the links\' symmetric group), and s_9 alone couples E8 and the links:')
say('       s_9 (e, c) = (s_theta e + sigma theta,  c_1 - <e, theta> + sigma, c_2, ..., c_k),  sigma = c_2 + ... + c_k')

def elements(n):
    k = n - 8; up = list(range(10, n + 1)); dn = up[::-1]
    E = {'a  tick (std)': STD, 'a\' tick (literal)': LIT}
    if k >= 2:
        E['c  tick then s_10..s_n'] = STD + up
        E['c\' tick then s_n..s_10'] = STD + dn
        E['b  s_n..s_10 then tick'] = dn + STD
        E['b\' s_1 s_2 ... s_n (literal, s_n first)'] = list(range(n, 0, -1))
        E['b" bipartite'] = [1, 4, 6, 8] + [j for j in range(10, n + 1, 2)] + [2, 3, 5, 7] + [j for j in range(9, n + 1, 2)]
    return E

def Pfor(name): return Plit if ('literal' in name) else Pstd
def Wfor(A):
    for nm, W, P in (('std', Wstd, Pstd), ('lit', Wlit, Plit)):
        if A == W: return nm, P
    return None, None

say('\n   elements studied: (a) the tick itself, the nine reflections of nodes 1..8 and 9 acting on E_n (standard and literal order);')
say('   (c) the tick followed by the reflections of the added nodes (ascending, descending): with the tick in a tree order this IS a Coxeter element of E_n;')
say('   (b) other Coxeter elements of E_n: added nodes first, the literal order, a bipartite order.  All (b), (c) are conjugate in W(E_n), but not by maps that keep E8.')
say('   NOTE: (b), (c) iterate a turn above the stack; by the project\'s split this is mixed-side (no ticks on E12\'s links); here it is a probe.')

RES = {}
for n in range(9, 17):
    s = ST_[n]; k = s['k']
    say('\n==== E%d: %d link(s) ====' % (n, k))
    for name, order in elements(n).items():
        T = s['word'](order); A, B, Cb, D = blocks(T)
        assert T.T * s['G'] * T == s['G']
        wn, P = Wfor(A)
        if P is None:
            P = projections(A); wn = 'own'
        cpT = sp.factor(T.charpoly(x).as_expr()); cpD = sp.factor(D.charpoly(x).as_expr())
        isperm = all(sorted(D[:, j]) == [0] * (k - 1) + [1] for j in range(k)) and all(sorted(D[i, :]) == [0] * (k - 1) + [1] for i in range(k))
        say('  -- %s: order %s' % (name, order))
        say('     E8 block = the tick W (%s): %s; links->E8 block rank %d; E8->links block rank %d; link block a permutation matrix: %s' % (wn, wn in ('std', 'lit'), B.rank(), Cb.rank(), isperm))
        say('     char poly on E_%d: %s' % (n, cpT))
        say('     link block D =', D.tolist(), ' char poly:', cpD)
        say('     cyclotomic factors of the link block: x+1 %s, x^2+x+1 %s, Phi_5 %s; of the whole element: x+1 %s, x^2+x+1 %s, Phi_5 %s' % tuple(
            [sp.rem(D.charpoly(x).as_expr(), PHI[a], x) == 0 for a in '235'] + [sp.rem(T.charpoly(x).as_expr(), PHI[a], x) == 0 for a in '235']))
        # the coupling: one application, k, a day, the common period
        Lp = lcm(30, k)
        ms = sorted({1, k, 30, Lp})
        row = {}
        for m in ms:
            Tm = mpow(T, m); Am, Bmm, Cm, Dm = blocks(Tm)
            d, proj, cut, ker = ring_content([list(Cm[j, :]) for j in range(k)], P)
            row[m] = (d, proj, cut, ker)
            say('     T^%d: E8 block = W^%d: %s; E8->links block: span dim %d; projections on rings (1,2,3,5) have ranks %s; span cut rings %s; kernel cut rings %s' % (m, m, Am == mpow(A, m), d, proj, cut, ker))
            for j in range(k):
                rp = ringparts(list(Cm[j, :]), P)
                say('        link %d: form %s ; |part|^2 by ring (1,2,3,5): %s' % (j + 1, list(Cm[j, :]), [str(v) for v in rp]))
        # first order (no feedback of the links into E8): sum_t D^(m-1-t) C A^t
        for m in sorted({30, Lp}):
            acc = sp.zeros(k, 8); Ap = sp.eye(8); Dp = [sp.eye(k)]
            for _ in range(m): Dp.append(D * Dp[-1])
            for t in range(m):
                acc += Dp[m - 1 - t] * Cb * Ap; Ap = A * Ap
            d, proj, cut, ker = ring_content([list(acc[j, :]) for j in range(k)], P)
            say('     first order over %d applications (sum_t D^(m-1-t) C W^t, no feedback): span dim %d; projection ranks %s; span cut rings %s; kernel cut rings %s' % (m, d, proj, cut, ker))
            for j in range(k):
                say('        link %d: |part|^2 by ring: %s' % (j + 1, [str(v) for v in ringparts(list(acc[j, :]), P)]))
        # everything a link block ever sees: span over m = 1..2 Lp
        rows = []; Tm = sp.eye(n)
        for m in range(1, min(2 * Lp, 120) + 1):
            Tm = T * Tm; rows += [list(Tm[8 + j, :8]) for j in range(k)]
        d, proj, cut, ker = ring_content(rows, P)
        say('     span of all link-feeding forms over m = 1..%d: dim %d; projection ranks %s; span cut rings %s; never seen (kernel cut rings) %s' % (min(2 * Lp, 120), d, proj, cut, ker))
        RES[(n, name)] = dict(row=row, cpD=cpD, cpT=cpT, all=(d, proj, cut, ker))

# ---------------------------------------------------------------- 2b. the bits by residue class: the clean statement
say('\n2b. residue classes.  g_t(alpha) = <W^t alpha, theta>.  S_(k,j)(alpha) = sum over t < lcm(30,k), t = j mod k, of g_t(alpha) = <alpha, B_(k,j)>.')
say('    ring content of the k vectors B_(k,j), k = 1..10, 12, 15, 30 (links k = n - 8):')
Wi = Wstd.inv()
thp = [theta]
for t in range(1, 30): thp.append(Wi * thp[-1])
BKJ = {}
for k in list(range(1, 11)) + [12, 15, 30]:
    Lp = lcm(30, k); vs = []
    for j in range(k):
        v = sp.zeros(8, 1)
        for t in range(Lp):
            if t % k == j: v += thp[t % 30]
        vs.append(v)
    BKJ[k] = vs
    d, proj, cut, ker = ring_content([list((C8 * v).T) for v in vs], Pstd)
    say('    k = %2d (E%d), gcd(30,k) = %2d: span dim %d; projection ranks on rings (1,2,3,5) %s; span cut rings %s; kernel cut rings %s; |parts|^2 of B_(k,0): %s' % (
        k, k + 8, gcd(30, k), d, proj, cut, ker, [str((Pstd[a] * vs[0]).dot(C8 * Pstd[a] * vs[0])) for a in RING]))
b = sp.Matrix(Tk.day_vector()); u2 = sp.Matrix((1, 2, 2, 3, 2, 2, 1, 1))
say('    k = 2: B_(2,0) - B_(2,1) =', list(BKJ[2][0] - BKJ[2][1]), ' a multiple of u2:', (BKJ[2][0] - BKJ[2][1]).cross if False else sp.Matrix.hstack(BKJ[2][0] - BKJ[2][1], u2).rank() == 1, '; B_(2,0) + B_(2,1) = b:', BKJ[2][0] + BKJ[2][1] == b)

# ---------------------------------------------------------------- 5. the frame by rings at E12
say('\n5. the frame by rings at E12.  <v, v> = sum f_i^2 - (sum f_i)^2 on four null links (time-like < 0).')
tk = {r: Lb.tick_frame_label(r) for r in R}
def place(r):
    l = tk[r].generation
    return 'none' if l is None else str(l)
def vec30(w): return sum((int(w[t]) * thp[t] for t in range(30)), sp.zeros(8, 1))
b2 = vec30([(-1) ** t for t in range(30)])
b3 = [vec30([3 * (t % 3 == j) - 1 for t in range(30)]) for j in range(3)]
b3c, b3s = b3[0], vec30([(0, 1, -1)[t % 3] for t in range(30)])
prim = lambda v: v / sp.gcd(list(v))
thirds = [vec30([1 * (t % 3 == j) for t in range(30)]) for j in range(3)]      # the three thirds of the day: sum = b
say('   vectors: b', list(b), '|b|^2', b.dot(C8 * b), '; b2', list(b2), b2.dot(C8 * b2), '; b3_0', list(b3[0]), b3[0].dot(C8 * b3[0]), '; b3_1', list(b3[1]), b3[1].dot(C8 * b3[1]), '; <b3_0,b3_1>', b3[0].dot(C8 * b3[1]))
FR = {'V1 (b, b2, b3_0, b3_1) = 30 P theta': [b, b2, b3[0], b3[1]],
      'V2 the same, each primitive': [prim(v) for v in (b, b2, b3[0], b3[1])],
      'V3 (b, b2, b3c, b3s)': [b, b2, b3c, b3s],
      'V4 (third_0, third_1, third_2, b2): the day in thirds and the alternation': thirds + [b2],
      'V5 E12 lattice: (even ticks, odd ticks) x ... = B_(4,j), j = 0..3 (residues mod 4 over 60 ticks)': BKJ[4],
      'V6 E14 for comparison: B_(6,j), j = 0..5 on six links': BKJ[6]}
ipr = lambda r, v: int((sp.Matrix(r).T * C8 * v)[0])
kind3 = lambda q: 'time-like' if q < 0 else 'space-like' if q > 0 else 'null'
proj_frame = {r: tuple(Fm.frame(r)) for r in R}
qf = lambda f: sum(a * a for a in f) - sum(f) ** 2
for nm, vs in FR.items():
    fr = {r: tuple(ipr(r, v) for v in vs) for r in R}
    kinds = Counter('zero' if not any(fr[r]) else kind3(qf(fr[r])) for r in R)
    d, proj, cut, ker = ring_content([list((C8 * v).T) for v in vs], Pstd)
    say('   %s:' % nm)
    say('      span dim %d, projection ranks %s, cut rings %s; kinds over the 240 roots: %s; values of <v,v>: %s' % (d, proj, cut, dict(kinds), sorted(Counter(qf(fr[r]) for r in R).items())[:14]))
    # blind to the place?  roots of one (kind, colour, T3): does v depend on the place
    g = defaultdict(lambda: defaultdict(set))
    for r in R: g[(tk[r].kind, tk[r].colour, str(tk[r].T3))][place(r)].add(fr[r])
    dep = sum(1 for kk in g if len({frozenset(v) for v in g[kk].values()}) > 1)
    say('      classes (tick kind, colour, T3) in which the frame differs between places: %d of %d' % (dep, len(g)))
    if nm.startswith('V1'):
        gk = defaultdict(lambda: [set(), set(), set(), 0])
        for r in R:
            e = gk[tk[r].kind]; e[0].add(fr[r]); e[1].add(qf(fr[r])); e[2].add(place(r)[:4]); e[3] += 1
        for kk in sorted(gk): say('        %-13s n=%3d  distinct frames %2d  places(types) %-28s <v,v> %s' % (kk, gk[kk][3], len(gk[kk][0]), sorted(gk[kk][2]), sorted(gk[kk][1])))
        # is the frame a function of (colour weights, T3, Y) alone, i.e. of the still five
        still = lambda r: tuple(Lb._y(r, Lb.CS5))
        gg = defaultdict(set)
        for r in R: gg[still(r)].add(fr[r])
        say('      frame is a function of the readings on the still five alone:', all(len(v) == 1 for v in gg.values()), '; distinct frames:', len(set(fr.values())), '; distinct still readings:', len(gg))
        say('      roots with zero frame (pure ring of five, the turning A4):', sum(1 for r in R if not any(fr[r])))
# project frame
C4 = sp.Matrix(Tk.turn_of_four().tolist()); C4i = C4.inv()
bs = [mpow(C4i, i) * b for i in range(4)]
assert all(tuple(ipr(r, v) for v in bs) == proj_frame[r] for r in R)
d, proj, cut, ker = ring_content([list((C8 * v).T) for v in bs], Pstd)
say('   the project\'s frame (f(C4^i a) = <a, C4^-i b>): span of the four vectors dim %d; projection ranks on rings (1,2,3,5) %s; span cut rings %s; kernel cut rings %s' % (d, proj, cut, ker))
for i, v in enumerate(bs): say('      C4^-%d b: |part|^2 by ring: %s' % (i, [str((Pstd[a] * v).dot(C8 * Pstd[a] * v)) for a in RING]))
V1 = sp.Matrix.hstack(b, b2, b3[0], b3[1]); VP = sp.Matrix.hstack(*bs)
say('      span(project frame) + span(frame by rings): dim', sp.Matrix.hstack(V1, VP).rank(), ' (common part dim', 4 + 4 - sp.Matrix.hstack(V1, VP).rank(), ')')
say('      kinds of the project frame over 240:', dict(Counter('zero' if not any(proj_frame[r]) else kind3(qf(proj_frame[r])) for r in R)))
say('      does C4 commute with W:', C4 * Wstd == Wstd * C4, '; does C4 keep the rings (C4 P_k = P_k C4):', [C4 * Pstd[a] == Pstd[a] * C4 for a in RING])
# the E12 lattice frame of element (c): rows of T^60's coupling block
s = ST_[12]; T = s['word'](STD + [10, 11, 12]); T60 = mpow(T, 60); T30 = mpow(T, 30)
for nm, M in (('T^30', T30), ('T^60', T60)):
    fr = {r: tuple(int((M[8 + j, :8] * sp.Matrix(r))[0]) for j in range(4)) for r in R}
    say('   element (c) at E12, %s, link coordinates of the image of a root (its E8 part aside): kinds %s' % (
        nm, dict(Counter('zero' if not any(fr[r]) else kind3(qf(fr[r])) for r in R))))

# ---------------------------------------------------------------- 6. ten
say('\n6. ten.')
turning = [r for r in R if Pstd['5'] * sp.Matrix(r) == sp.Matrix(r)]
still = [r for r in R if all(inner(r, t) == 0 for t in turning)]
say('   roots inside the ring of five (turning A4):', len(turning), '; roots orthogonal to them (still A4):', len(still))
def objects(roots):
    h = sp.Matrix([1, 7, 49, 343, 2401, 16807, 117649, 823543][:8]).T
    pos = [r for r in roots if (h * C8 * sp.Matrix(r))[0] > 0]
    simp = [r for r in pos if not any(tuple(a - c for a, c in zip(r, q)) in pos for q in pos)]
    assert len(simp) == 4
    # chain order
    adj = {r: [q for q in simp if inner(r, q) == -1] for r in simp}
    end = [r for r in simp if len(adj[r]) == 1][0]; ch = [end]
    while len(ch) < 4: ch.append([q for q in adj[ch[-1]] if q not in ch][0])
    e = sum((Fr(5 - i - 1, 5) * sp.Matrix(ch[i]) for i in range(4)), sp.zeros(8, 1)); out = [e]
    for i in range(4): out.append(out[-1] - sp.Matrix(ch[i]))
    return out
OT, OS = objects(turning), objects(still)
obj = OT + OS
gram = sp.Matrix(10, 10, lambda i, j: obj[i].dot(C8 * obj[j]))
say('   ten objects: Gram = (delta - 1/5) inside each five, 0 between:', all(gram[i, j] == ((1 if i == j else 0) - sp.Rational(1, 5) if (i < 5) == (j < 5) else 0) for i in range(10) for j in range(10)))
perm = []
for o in obj:
    im = Wstd * o; perm.append([i for i in range(10) if obj[i] == im][0] if any(obj[i] == im for i in range(10)) else None)
def cyc(p):
    seen, out = set(), []
    for i in range(len(p)):
        if i in seen: continue
        c, j = 0, i
        while j not in seen: seen.add(j); j = p[j]; c += 1
        out.append(c)
    return sorted(out, reverse=True)
say('   W permutes the ten objects:', perm, ' cycle type', cyc(perm))
Pm = sp.zeros(10, 10)
for i, j in enumerate(perm): Pm[j, i] = 1
say('   permutation matrix on Z^10: char poly', sp.factor(Pm.charpoly(x).as_expr()), ' = (x-1)^2 times that of W:', sp.expand(Pm.charpoly(x).as_expr() - (x - 1) ** 2 * Wstd.charpoly(x).as_expr()) == 0)
say('   reduced permutation representation (Z^10 mod the all-ones line, or sum zero): dimension 9, not 8: so literally NO; W = Z^10 modulo the two fixed lines (the sum over each five), over Q.')
# integral structure: lattices Q = root lattice A4+A4 (sum zero in each five), E8, P = span of the ten objects
OM = sp.Matrix.hstack(*obj)                      # 8 x 10, entries in fifths
say('   lattice spanned by the ten objects (P = Z^10 / two fixed lines): 5 x objects integral:', all(z.is_integer for v in obj for z in 5 * v))
from sympy.matrices.normalforms import smith_normal_form
H = smith_normal_form((5 * OM).applyfunc(sp.Integer), domain=sp.ZZ)
dgs = [abs(H[i, i]) for i in range(8)]
say('   Smith form of 5 x (objects): diagonal', dgs, ' so [P : E8] =', sp.prod([sp.Rational(5, d) for d in dgs]))
rootsQ = sp.Matrix.hstack(*[obj[i] - obj[i + 1] for i in (0, 1, 2, 3, 5, 6, 7, 8)])
say('   root lattice of the two A4 (sum zero in each five): index in E8 =', abs(rootsQ.det()))
# W as integer matrices on the three lattices, and the invariants: Smith forms of Phi_d(W)
def on_basis(Bas, M):  # Bas columns = lattice basis in E8 coordinates (rational), returns integer matrix of M
    X = Bas.inv() * M * Bas
    assert all(z.is_integer for z in X); return X
# basis of P: objects 0..3 and 5..8 (each five sums to zero)
BasP = sp.Matrix.hstack(*[obj[i] for i in (0, 1, 2, 3, 5, 6, 7, 8)])
WE, WQ, WP = Wstd, on_basis(rootsQ, Wstd), on_basis(BasP, Wstd)
def poly_at(M, p):
    co = sp.Poly(p, x).all_coeffs(); out = sp.zeros(8)
    for c in co: out = out * M + c * sp.eye(8)
    return out
def snf(M):
    H = smith_normal_form(M, domain=sp.ZZ); return sorted(abs(H[i, i]) for i in range(8))
say('   Smith forms (invariants of the lattice with W as a module over Z[x]) of Phi(W), on  E8 | root lattice A4+A4 (permutation, sum zero) | weight lattice (permutation modulo fixed lines):')
same = {'Q': True, 'P': True}
for nm, p in [('x-1', x - 1), ('x+1', x + 1), ('x^2+x+1', x**2 + x + 1), ('Phi_5', PHI['5']), ('Phi_6 = x^2-x+1', x**2 - x + 1), ('Phi_10', x**4 - x**3 + x**2 - x + 1), ('x^5-1', x**5 - 1), ('x^6-1', x**6 - 1), ('x^3-1', x**3 - 1), ('x^2-1', x**2 - 1)]:
    a, q, p_ = snf(poly_at(WE, p)), snf(poly_at(WQ, p)), snf(poly_at(WP, p))
    same['Q'] &= (a == q); same['P'] &= (a == p_)
    say('      %-16s %s | %s | %s' % (nm, a, q, p_))
say('   E8 with W has the same invariants as the sum-zero permutation lattice:', same['Q'], '; as the permutation lattice modulo fixed lines:', same['P'])
# is E8 a direct sum of a lattice in the still part and one in the turning part?  (both permutation lattices are)
P5 = Pstd['5']
K5 = sp.Matrix.hstack(*[sp.Matrix(v) for v in (sp.eye(8) - P5).nullspace()])   # ring of five subspace basis (rational)
def int_basis(sub):  # integer basis of E8 cut subspace (columns), via nullspace of the complementary projection made primitive
    M = sp.Matrix.hstack(*sub); d = sp.ilcm(*[z.q for z in M]); M = (M * d).applyfunc(sp.Integer)
    # saturate: Hermite on transpose
    from sympy.polys.matrices import DomainMatrix
    from sympy.polys.matrices.normalforms import smith_normal_form as snf_dm
    # saturation by solving: lattice = {v integer : v in column space}.  use nullspace of the orthogonal projector
    return M
A_ = (sp.eye(8) - P5).nullspace(); B_ = P5.nullspace()
def sat(vecs):
    """integer basis of Z^8 cut span(vecs): kernel lattice of the integer matrix whose rows cut out the span"""
    M = sp.Matrix.hstack(*vecs); N = M.T.nullspace()                 # rows orthogonal (plain dot) to the span
    Nm = sp.Matrix.hstack(*N).T; d = sp.ilcm(*[z.q for z in Nm]); Nm = (Nm * d).applyfunc(sp.Integer)
    # integer kernel of Nm: use Smith/Hermite via sympy's nullspace then primitive saturation by LLL-free method: column-style HNF
    from sympy.matrices.normalforms import hermite_normal_form
    r = Nm.shape[0]; n_ = 8
    # extended: find unimodular U with Nm U = [H 0]; kernel = last n-r columns of U.  do it by integer column reduction
    U = sp.eye(n_); Mx = Nm.copy()
    row = 0; col = 0
    while row < r and col < n_:
        nz = [j for j in range(col, n_) if Mx[row, j] != 0]
        if not nz: row += 1; continue
        while len(nz) > 1:
            j0 = min(nz, key=lambda j: abs(Mx[row, j]))
            for j in nz:
                if j != j0:
                    q = Mx[row, j] // Mx[row, j0]
                    Mx[:, j] = Mx[:, j] - q * Mx[:, j0]; U[:, j] = U[:, j] - q * U[:, j0]
            nz = [j for j in range(col, n_) if Mx[row, j] != 0]
        j0 = nz[0]
        if j0 != col:
            Mx.col_swap(j0, col); U.col_swap(j0, col)
        row += 1; col += 1
    ker = U[:, col:]
    assert (Nm * ker).is_zero_matrix and ker.shape[1] == len(vecs)
    return ker
L5, Lrest = sat(A_), sat(B_)
say('   E8 = (E8 cut ring of five) + (E8 cut the rest)?  index of that sum in E8:', abs(sp.Matrix.hstack(L5, Lrest).det()), ' (the ring of five\'s lattice has Gram determinant', (L5.T * C8 * L5).det(), ', the rest', (Lrest.T * C8 * Lrest).det(), ')')
say('   so over Z the tick on E8 is NOT a sum of a module on the turning five and one on the still five, while both permutation lattices are: E8 sits strictly between them, index 5 each way (the glue).')
# E18
s = ST_[18]; n = 18; k = 10
say('   E18: ten links, Gram -1 off the diagonal, signature (9,1):', ST.signature(18))
for name, order in [('Coxeter (tick then s_10..s_18)', STD + list(range(10, 19))), ('the tick alone', STD),
                    ('s on the sub-chain A4 + A2 + A1 of the added nodes (10,11,12,13 | 15,16 | 18; nodes 14, 17 left out)', [10, 11, 12, 13, 15, 16, 18]),
                    ('the tick, then that', STD + [10, 11, 12, 13, 15, 16, 18])]:
    T = s['word'](order); A, B, Cb, D = blocks(T)
    isperm = all(sorted(D[:, j]) == [0] * (k - 1) + [1] for j in range(k))
    ct = cyc([[i for i in range(k) if D[i, j] == 1][0] for j in range(k)]) if isperm else None
    say('   %s: link block a permutation: %s, cycle type %s; char poly of the link block: %s; E8 untouched: %s' % (name, isperm, ct, sp.factor(D.charpoly(x).as_expr()), A == sp.eye(8) and B.is_zero_matrix and Cb.is_zero_matrix))
say('   char poly of E18\'s Coxeter element:', sp.factor(s['word'](STD + list(range(10, 19))).charpoly(x).as_expr()))
# phi: objects to links
ys = {r: [sp.Rational(1) * (sp.Matrix(r).T * C8 * o)[0] for o in obj] for r in R}
say('   phi(alpha) = sum_i <alpha, o_i> n_i on E18\'s ten links: <phi, phi> = sum y^2 - (sum y)^2 = 2 for all 240 roots:', all(sum(y * y for y in ys[r]) - sum(ys[r]) ** 2 == 2 for r in R),
    '; sum y = 0:', all(sum(ys[r]) == 0 for r in R), '; coordinates in fifths (not a lattice map):', sorted({y.q for r in R for y in ys[r]}),
    '; phi(W alpha) = sigma phi(alpha) with sigma the (5)(3)(2) of the links:', all([sp.Rational(1) * (sp.Matrix(list(Wstd * sp.Matrix(r))).T * C8 * obj[perm[i]])[0] for i in range(10)] == ys[r] for r in R))

# ---------------------------------------------------------------- 4b. the cyclotomic part of the Coxeter element of E_n and where it sits
say('\n4b. Coxeter element of E_n (tick then s_10..s_n): each cyclotomic factor Phi of its char poly; the space ker Phi(T): dimension, ranks of its E8 part on the rings (1,2,3,5), rank of its link part, inertia (plus, minus, zero) of the form on it')
def inertia(Gm):
    """(plus, minus, zero) of a rational symmetric matrix, by exact congruence"""
    A = sp.Matrix(Gm).copy(); m = A.shape[0]; pos = neg_ = 0; done = 0
    while done < m:
        piv = next((t for t in range(done, m) if A[t, t] != 0), None)
        if piv is None:
            off = next(((a, c) for a in range(done, m) for c in range(a + 1, m) if A[a, c] != 0), None)
            if off is None: break
            a, c = off; A[a, :] = A[a, :] + A[c, :]; A[:, a] = A[:, a] + A[:, c]; continue
        if piv != done:
            A.row_swap(piv, done); A.col_swap(piv, done)
        d = A[done, done]
        if d > 0: pos += 1
        else: neg_ += 1
        for t in range(done + 1, m):
            f = A[t, done] / d
            if f != 0: A[t, :] = A[t, :] - f * A[done, :]; A[:, t] = A[:, t] - f * A[:, done]
        done += 1
    return (pos, neg_, m - pos - neg_)
def cyclo_factors(p):
    out = []
    for f, mult in sp.factor_list(p)[1]:
        for d in range(1, 200):
            if sp.expand(f - sp.cyclotomic_poly(d, x)) == 0: out.append((d, f, mult)); break
    return out
for n in list(range(9, 17)) + [18]:
    s = ST_[n]; k = n - 8
    T = s['word'](STD + list(range(10, n + 1))); cp = T.charpoly(x).as_expr()
    say('   E%d: char poly %s' % (n, sp.factor(cp)))
    for d, f, mult in cyclo_factors(cp):
        co = sp.Poly(f, x).all_coeffs(); M = sp.zeros(n)
        for c in co: M = M * T + c * sp.eye(n)
        ns = M.nullspace()
        if not ns: continue
        V = sp.Matrix.hstack(*ns); E = V[:8, :]; Lk = V[8:, :]
        Gm = V.T * s['G'] * V
        ev = inertia(Gm)
        say('      Phi_%d (multiplicity %d): dim %d; E8 part: rank %d, ranks on rings %s; link part rank %d; inertia of the form on it: %s' % (
            d, mult, V.shape[1], E.rank(), [(Pstd[a] * E).rank() for a in RING], Lk.rank(), ev))
        if V.shape[1] <= 2:
            for j in range(V.shape[1]):
                v = V[:, j]; den = sp.ilcm(*[z.q for z in v]); v = v * den
                say('         vector: E8 part %s, links %s; |P_k E8 part|^2 by ring %s' % (list(v[:8]), list(v[8:]), [str((Pstd[a] * v[:8, 0]).dot(C8 * Pstd[a] * v[:8, 0])) for a in RING]))
say('\n7. summary table: storey, element, m, span dim of the E8->links block of T^m, projection ranks on rings (1,2,3,5), span cut rings; then the char poly of the link block')
for (n, name), v in RES.items():
    for m, (d, proj, cut, ker) in v['row'].items():
        say('   E%-2d %-42s T^%-3d dim %d proj %s cut %s' % (n, name, m, d, proj, cut))
    say('   E%-2d %-42s all m: dim %d proj %s cut %s | link block: %s' % (n, name, v['all'][0], v['all'][1], v['all'][2], v['cpD']))
say('\ndone.')
