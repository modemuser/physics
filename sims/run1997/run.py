"""Run 1997: the modems as mirrors. Which storey a root first appears at; the part of the turn of E_(k+h) that is E_k's
own turn come back (the pocket); what it sees of the 240 roots; what it returns on E12's four links. Exact (sympy
rationals, Fractions); numpy floats only for the by-hand formula of the factors and the guide of step 4.
PYTHONPATH=. .venv/bin/python sims/run1997/run.py"""
import sys; sys.dont_write_bytecode = True
import os, json, math
from collections import Counter, defaultdict
from fractions import Fraction as Fr
import numpy as np, sympy as sp
from physics.e8 import ROOTS, CARTAN, inner, act
import physics.labels as Lb, physics.spacetime as S
from physics.tick import turn_of_four, turn_of_three, counts, day_vector, STANDARD_ORDER

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))
LOG = []
def P(*a):
    s = ' '.join(str(x) for x in a); LOG.append(s); print(s, flush=True)
x = sp.symbols('x')
def fmt(v):
    v = sp.nsimplify(v); return str(v)
def cnt(c): return '{' + ', '.join('%s: %d' % (k, c[k]) for k in sorted(c, key=lambda z: (float(z) if not isinstance(z, tuple) else z))) + '}'

# ------------------------------------------------------------------ labels
old = {r: Lb.old_label(r) for r in ROOTS}; tk = {r: Lb.tick_frame_label(r) for r in ROOTS}
def storey(r): return max(i + 1 for i in range(8) if r[i] != 0)
ST = {r: storey(r) for r in ROOTS}
def places(r):
    l = Lb._turning_label(Lb._y(r, Lb.CSB5))
    if l is None: return 'none'
    if l[0] == '1': return 'one place %d (%+d)' % (l[1], l[2])
    if l[0] == '2': return 'two places %s (%+d)' % (''.join(map(str, l[1])), l[2])
    return 'ring root %d>%d' % (l[1], l[2]) if l[0] == 'r' else str(l)
def ptype(r):
    l = Lb._turning_label(Lb._y(r, Lb.CSB5))
    return 'none' if l is None else {'1': 'one place', '2': 'two places', 'r': 'ring root'}.get(l[0], '?')

P('================ STEP 1: the storey at which each root first appears ================')
slab = Counter(ST.values()); P('slabs (roots new at E1..E8):', [slab[k] for k in range(1, 9)], ' sum', sum(slab.values()))
P('\n-- older labels: storey by kind and copy (number of roots) --')
tab = defaultdict(Counter)
for r in ROOTS:
    l = old[r]; tab[(l.kind.lstrip('-') if l.generation else l.kind, abs(l.generation) if l.generation else 0)][ST[r]] += 1
for key in sorted(tab): P('   %-22s copy %s : storeys %s' % (key[0], key[1] or '-', dict(sorted(tab[key].items()))))
bycopy = defaultdict(Counter)
for r in ROOTS:
    if old[r].generation: bycopy[abs(old[r].generation)][ST[r]] += 1
P('   by copy alone:', {c: dict(v) for c, v in sorted(bycopy.items())})
P('   storey is a function of the copy on the 128 matter roots:', all(len(v) == 1 for v in bycopy.values()),
  '; storey separates kinds inside a copy:', any(len({ST[r] for r in ROOTS if old[r].generation == c}) > 1 for c in (1, 2, 3, 4)))
C4 = turn_of_four(); P3 = turn_of_three()
for nm, Mx in (('C4 = s_theta s_8 s_7', C4), ('the turn of three s_7 s_8', P3)):
    mv = defaultdict(Counter)
    for r in ROOTS:
        if old[r].generation and old[r].generation > 0:
            q = act(Mx, r); mv[old[r].generation][(old[q].generation, ST[q])] += 1
    P('   moved by %s: copy -> (copy, storey) of the image:' % nm, {c: dict(v) for c, v in sorted(mv.items())})
P('\n-- the tick\'s labels: storey by kind, by place type, by count class (E, Q) --')
t2 = defaultdict(Counter); t3 = defaultdict(Counter); t4 = defaultdict(Counter); t5 = defaultdict(Counter)
for r in ROOTS:
    t2[tk[r].kind][ST[r]] += 1; t3[ptype(r)][ST[r]] += 1; t4[counts(r)][ST[r]] += 1; t5[(tk[r].kind, places(r))][ST[r]] += 1
for k in sorted(t2): P('   kind %-14s: storeys %s' % (k, dict(sorted(t2[k].items()))))
for k in sorted(t3): P('   %-12s: storeys %s' % (k, dict(sorted(t3[k].items()))))
for k in sorted(t4): P('   counts (E, Q) = %s: storeys %s' % (k, dict(sorted(t4[k].items()))))
P('   kind x place (single places and pairs), storeys:')
for k in sorted(t5):
    if k[0] in ('Q', 'u^c', 'd^c', 'L', 'e^c', 'nu^c/singlet'): P('      %-13s %-22s %s' % (k[0], k[1], dict(sorted(t5[k].items()))))
P('   storey a function of (kind, place) in the tick\'s labels:', all(len(v) == 1 for v in t5.values()),
  '; number of (kind, place) classes with more than one storey:', sum(len(v) > 1 for v in t5.values()), 'of', len(t5))

# ------------------------------------------------------------------ Coxeter elements
def cartanN(n): return sp.Matrix(S.cartan(n))
def refl(C, i):
    n = C.shape[0]; R = sp.eye(n); R[i, :] = R[i, :] - C[i, :]; return R
def coxeter(C, order):                      # order: nodes 1-based, the first is applied first
    M = sp.eye(C.shape[0])
    for i in order: M = refl(C, i - 1) * M
    return M
def std_order(n): return [i for i in (4, 2, 3, 5, 1, 6, 7, 8) if i <= n] + list(range(9, n + 1))
def bip_order(n):                           # one colour class, then the other (node 4's class last)
    col = {4: 0, 2: 1, 3: 1, 5: 1, 1: 0}
    for i in range(6, n + 1): col[i] = 1 - col[i - 1]
    return [i for i in range(1, n + 1) if col.get(i, 0) == 1 and i <= n] + [i for i in range(1, n + 1) if col.get(i, 0) == 0 and i <= n]
def polyat(p, M):
    out = sp.zeros(*M.shape)
    for c in sp.Poly(p, x).all_coeffs(): out = out * M + c * sp.eye(M.shape[0])
    return out
def intbasis(K):
    B = []
    for v in K.nullspace():
        d = sp.ilcm(*[sp.fraction(e)[1] for e in v]); B.append((v * d).T)
    return sp.Matrix.vstack(*B) if B else sp.zeros(0, K.shape[0])
def posdef(G): return all(G[:i, :i].det() > 0 for i in range(1, G.shape[0] + 1))
R8 = [sp.Matrix(8, 1, list(r)) for r in ROOTS]
C8 = sp.Matrix(CARTAN.tolist())

# functionals of the older labels (as in run 1992)
matter = [r for r in ROOTS if old[r].generation]
def BLk(l):
    k = l.kind; s = -1 if k.startswith('-') else 1; k = k.lstrip('-')
    return s * {'u': Fr(1, 3), 'd': Fr(1, 3), 'u^c': Fr(-1, 3), 'd^c': Fr(-1, 3), 'e': Fr(-1), 'nu': Fr(-1), 'e^c': Fr(1), 'nu^c': Fr(1)}[k]
cols = sp.symbols('x1:9')
solB = list(sp.linsolve((sp.Matrix([list(r) for r in matter]), sp.Matrix([sp.Rational(BLk(old[r]).numerator, BLk(old[r]).denominator) for r in matter])), list(cols)))
rowBL = list(solB[0]); assert not any(v.free_symbols for v in rowBL)
def unit(i): v = [0] * 8; v[i] = 1; return v
rowY = [0, 0, 0, sp.Rational(-5, 6), 1, 0, 0, 0]
FUN = sp.Matrix([rowY, list(C8.row(1) / 2), list(C8.row(0)), list(C8.row(2)), rowBL, unit(5), unit(6), unit(7)])
FNAMES = ['Y', 'T3', 'p1', 'p3', '(B-L)', 'c6', 'c7', 'c8']; assert FUN.rank() == 8
FUNinv = FUN.inv()
def asform(row):                            # a row vector on (c1..c8) written in the eight forms
    co = sp.Matrix([list(row)]) * FUNinv
    return ' + '.join('(%s) %s' % (co[i], FNAMES[i]) for i in range(8) if co[i] != 0) or '0'

# E12: links, the Phi_3 plane
C12 = cartanN(12); LK = [sp.Matrix(12, 1, list(v)) for v in S.null_links(12)]
LG = sp.Matrix(4, 4, lambda i, j: (LK[i].T * C12 * LK[j])[0]); assert LG == sp.eye(4) - sp.ones(4, 4)
LGinv = LG.inv()
cyc = lambda m: sp.cyclotomic_poly(m, x)
def proj_data(B, C):                        # projection onto the row space of B for the form C
    G = B * C * B.T; return G, B.T * G.inv() * B * C
B12 = intbasis(polyat(cyc(3), coxeter(C12, std_order(12)))); G12, PR12 = proj_data(B12, C12)
P('\nE12, standard order: the Phi_3 plane has dimension', B12.shape[0], ', Gram', G12.tolist(), ', zero nodes', [j + 1 for j in range(12) if all(B12[i, j] == 0 for i in range(B12.shape[0]))])
# the root's own frame (CRY-1734): d_i = C4^-i b
bday = sp.Matrix(8, 1, list(day_vector(STANDARD_ORDER)))

C4i = sp.Matrix(np.array(C4).tolist()).inv()
DAYF = sp.Matrix.vstack(*[((C4i ** i) * bday).T * C8 for i in range(4)])
RES = {}
def mirror(N, k, parts, order_name, detail=True):
    tag = 'E%d, %s part, storey E%d, %s order' % (N, ' '.join('Phi_%d' % m for m in parts), k, order_name)
    P('\n================ MIRROR: %s ================' % tag)
    C = cartanN(N); od = std_order(N) if order_name == 'standard' else bip_order(N)
    M = coxeter(C, od); pol = sp.prod([cyc(m) for m in parts])
    B = intbasis(polyat(pol, M)); d = B.shape[0]
    zero = [j + 1 for j in range(N) if all(B[i, j] == 0 for i in range(d))]
    G, PR = proj_data(B, C)
    P('  dimension', d, '(degree of the factor %d); zero nodes' % sp.degree(pol, x), zero, '; positive definite:', posdef(G), '; det of the Gram of this basis', G.det())
    out = dict(dim=d, zero=zero)
    # the copy of E_k's turn
    Ck = cartanN(k) if k >= 3 else None
    odk = [i for i in od if i <= k]; ck = coxeter(Ck, odk)
    Rk = B[:, :k]
    P('  restriction to the first %d nodes: rank' % k, Rk.rank(), '; lies in ker of the same factor of c_%d:' % k, (polyat(pol, ck) * Rk.T).is_zero_matrix,
      '; char. polynomial of c_%d:' % k, sp.factor(ck.charpoly(x).as_expr()))
    same = ((B * M.T)[:, :k] == Rk * ck.T); rev = ((B * M.T)[:, :k] == Rk * ck.inv().T)
    P('  restriction intertwines c_%d with c_%d: same turn %s, reversed turn %s' % (N, k, same, rev))
    tail = list(range(k + 1, N)); odA = [i for i in od if i > k + 1]
    CA = C.extract(tail, tail); MA = sp.eye(len(tail))
    for i in odA: MA = refl(CA, i - k - 2) * MA
    RA = B.extract(list(range(d)), tail)
    P('  restriction to the chain A_%d (nodes %d..%d): rank' % (len(tail), k + 2, N), RA.rank(), '; same turn', (B * M.T).extract(list(range(d)), tail) == RA * MA.T,
      '; reversed', (B * M.T).extract(list(range(d)), tail) == RA * MA.inv().T, '; Coxeter number of the chain', len(tail) + 1)
    Gk = Rk * Ck * Rk.T; GA = RA * CA * RA.T
    P('  form on the pocket = form of E_%d on the restriction + form of the chain:' % k, G == Gk + GA)
    if Rk.rank() == d:
        kap = sp.factor((Gk.inv() * G).charpoly(x).as_expr())
        roots = sorted(float(z.real) for z in np.linalg.eigvals(np.array((Gk.inv() * G).tolist(), dtype=float)))
        P('  factor kappa = |p|^2_N / |p restricted|^2_k: char. polynomial of Gk^-1 G:', kap)
        P('     kappa values:', ['%.10f' % z for z in roots], '; one factor for the whole pocket:', (G == sp.nsimplify(roots[0], rational=False) * Gk) if len(set(round(z, 9) for z in roots)) == 1 else False)
        # by hand: kappa_m = 1 + h u(m)^2 / (2 sin^2(pi m / h)), u = end entries of the unit eigenvector of E_k's adjacency matrix
        A = 2 * np.eye(k) - np.array(Ck.tolist(), dtype=float); ev, evec = np.linalg.eigh(A); hA = len(tail) + 1
        ends = [k - 1] if k >= 4 else [1, 2]
        hand = []
        for j in range(k):
            for m in range(1, hA):
                if abs(ev[j] - 2 * math.cos(math.pi * m / hA)) < 1e-9 and any(math.gcd(m, hA) == hA // q for q in parts):
                    hand.append(1 + hA * sum(evec[e, j] for e in ends) ** 2 / (2 * math.sin(math.pi * m / hA) ** 2))
        P('     by hand, 1 + h u_end(m)^2 / (2 sin^2(pi m/h)):', ['%.10f' % z for z in sorted(hand)])
        out['kappa'] = roots
    # what the mirror sees: squared projection of each root
    PR8 = PR[:, :8]; Q = (C * PR)[:8, :8]                      # n(r) = r^T Q r
    assert Q == Q.T
    nr = {}
    for r, v in zip(ROOTS, R8): nr[r] = (v.T * Q * v)[0]
    bys = defaultdict(Counter)
    for r in ROOTS: bys[ST[r]][nr[r]] += 1
    P('  squared projection of the 240 roots on the pocket, by storey of the root (value: number of roots):')
    for s in range(1, 9):
        vals = bys[s]; mean = sum(v * c for v, c in vals.items()) / sum(vals.values())
        P('     storey %d (%3d roots)%s: mean %s = %.4f; zero %d; values %s' % (s, sum(vals.values()), ' <- own' if s == k else '', mean, float(mean), vals.get(0, 0), cnt(vals)))
    P('     zeros among the 240:', sum(1 for r in ROOTS if nr[r] == 0), '; sum over the 240 roots:', sum(nr.values()), '(= 60 x dimension seen through E8: rank of Q %d)' % Q.rank())
    own = [nr[r] for r in ROOTS if ST[r] == k]; low = [nr[r] for r in ROOTS if ST[r] < k]; high = [nr[r] for r in ROOTS if ST[r] > k]
    mean = lambda L: (sum(L) / len(L)) if L else None
    P('     means: own storey', mean(own), '; lower storeys', mean(low), '; higher storeys', mean(high))
    out['means'] = [str(mean(own)), str(mean(low)), str(mean(high))]; out['zeros'] = sum(1 for r in ROOTS if nr[r] == 0)
    if detail:
        P('  older labels, squared projection by kind over copies 1..4 (particles; a kind with colour: the multiset over colours):')
        for kd in ('nu', 'e', 'u', 'd', 'nu^c', 'e^c', 'u^c', 'd^c'):
            P('     %-5s' % kd, ' | '.join(','.join(str(v) for v in sorted(nr[r] for r in ROOTS if old[r].kind == kd and old[r].generation == c)) for c in (1, 2, 3, 4)))
        P('     by copy (64 particles): mean', [str(mean([nr[r] for r in ROOTS if old[r].generation == c])) for c in (1, 2, 3, 4)],
          '; the multiset of a copy equals copy 1\'s:',
          [sorted(nr[r] for r in ROOTS if old[r].generation == c) == sorted(nr[r] for r in ROOTS if old[r].generation == 1) for c in (1, 2, 3, 4)])
        gauge = defaultdict(Counter)
        for r in ROOTS:
            if not old[r].generation: gauge[old[r].kind][nr[r]] += 1
        for kd in sorted(gauge): P('     %-22s %s' % (kd, cnt(gauge[kd])))
        P('  the tick\'s labels, squared projection by kind and place type:')
        tt = defaultdict(Counter)
        for r in ROOTS: tt[(tk[r].kind, ptype(r))][nr[r]] += 1
        for kd in sorted(tt): P('     %-14s %-10s %s' % (kd[0], kd[1], cnt(tt[kd])))
    # back into E12
    if N >= 12: Y = C12.inv() * (C * PR)[:12, :8]
    else: Y = sp.Matrix.vstack(PR8, sp.zeros(12 - N, 8))
    Tm = sp.Matrix.vstack(*[(LK[j].T * C12 * Y) for j in range(4)])      # <y, n_j>
    Fm = LGinv * Tm                                                     # f_i(r) = row i . r
    YM = sp.Matrix.hstack(*LK) * Fm; Y8 = Y - YM
    assert (C12[:8, :] * YM).is_zero_matrix
    Trow = sp.ones(1, 4) * Fm
    P('  BACK INTO E12 (orthogonal projection of the mirror part on E12; f_i = its coefficients on the four links):')
    P('     rank of the four link forms', Fm.rank(), '; rank together with the body\'s own four day forms <r, C4^-i b> (rank %d):' % DAYF.rank(), sp.Matrix.vstack(Fm, DAYF).rank())
    for i in range(4): P('     f_%d = %s' % (i + 1, asform(Fm.row(i))))
    P('     own time T = sum f_i =', asform(Trow))
    vals = {}
    for r, v in zip(ROOTS, R8):
        f = Fm * v; T = sum(f); m2 = T * T - sum(a * a for a in f)
        y = Y * v; y8 = Y8 * v; n8 = (y8.T * C12 * y8)[0]; n3 = (y.T * C12 * PR12 * y)[0]
        vals[r] = (T, m2, n8, n3, tuple(f))
    lightlike = sum(1 for r in ROOTS if vals[r][1] == 0 and any(vals[r][4])); zerof = sum(1 for r in ROOTS if not any(vals[r][4]))
    P('     of 240 roots: nothing on the links %d; null (m^2 = 0, not zero) %d; time-like %d; space-like %d' % (zerof, lightlike,
      sum(1 for r in ROOTS if vals[r][1] > 0), sum(1 for r in ROOTS if vals[r][1] < 0)))
    for s in range(1, 9):
        L = [r for r in ROOTS if ST[r] == s]
        P('     storey %d%s: T in [%s, %s]; m^2 in [%s, %s] (%d values); |E8 part|^2 in [%s, %s]; |Phi_3-plane part|^2 in [%s, %s]' % (
            s, ' <- own' if s == k else '', min(vals[r][0] for r in L), max(vals[r][0] for r in L), min(vals[r][1] for r in L), max(vals[r][1] for r in L),
            len({vals[r][1] for r in L}), min(vals[r][2] for r in L), max(vals[r][2] for r in L), min(vals[r][3] for r in L), max(vals[r][3] for r in L)))
    if detail:
        P('     older labels: (T, m^2) by kind over copies 1..4 (first colour state listed by sorted T):')
        for kd in ('nu', 'e', 'u', 'd', 'nu^c', 'e^c', 'u^c', 'd^c'):
            P('        %-5s' % kd, ' | '.join(' '.join('(%s, %s)' % (vals[r][0], vals[r][1]) for r in sorted((r for r in ROOTS if old[r].kind == kd and old[r].generation == c), key=lambda r: vals[r][0])) for c in (1, 2, 3, 4)))
        ownm = sorted({abs(vals[r][1]) for r in ROOTS if ST[r] == k and vals[r][1] != 0})
        P('     |m^2| on the own storey: min %s, max %s, ratio %s' % ((ownm[0], ownm[-1], '%.3f' % float(ownm[-1] / ownm[0])) if ownm else ('-', '-', '-')))
        allm = sorted({abs(vals[r][1]) for r in matter if vals[r][1] != 0})
        P('     |m^2| on the 128 matter roots: min %s = %.5f, max %s = %.5f, ratio %s' % ((allm[0], float(allm[0]), allm[-1], float(allm[-1]), '%.3f' % float(allm[-1] / allm[0])) if allm else ('-', 0, '-', 0, '-')))
        out['m2_matter'] = [float(allm[0]), float(allm[-1])] if allm else None
        out['m2_own'] = [float(ownm[0]), float(ownm[-1])] if ownm else None
    out['T'] = asform(Trow)
    RES[tag] = out
    return nr, vals

# E3's turn in E9 (the carriers 2 and 3) and E4's
P('\n================ STEP 2 and 3 ================')
P('char. polynomial of E3 (nodes 1, 2, 3: A2 x A1), standard order:', sp.factor(coxeter(cartanN(3), [2, 3, 1]).charpoly(x).as_expr()),
  '; of E9:', sp.factor(coxeter(cartanN(9), std_order(9)).charpoly(x).as_expr()))
ALL = {}
ALL['E9/3'] = mirror(9, 3, [2, 3], 'standard')
ALL['E9/4'] = mirror(9, 4, [5], 'standard')
ALL['E13'] = mirror(13, 5, [8], 'standard')
ALL['E18'] = mirror(18, 6, [12], 'standard')
ALL['E25'] = mirror(25, 7, [18], 'standard')
ALL['E38'] = mirror(38, 8, [30], 'standard')
P('\n######## the whole of E_k\'s polynomial come back (Phi_h with the other factors) ########')
mirror(13, 5, [2, 8], 'standard', detail=False)
mirror(18, 6, [3, 12], 'standard', detail=False)
mirror(25, 7, [2, 18], 'standard', detail=False)
P('\n######## the same in the bipartite order (does the answer depend on the order of the reflections) ########')
BIP = {}
BIP['E9/3'] = mirror(9, 3, [2, 3], 'bipartite', detail=False)
BIP['E9/4'] = mirror(9, 4, [5], 'bipartite', detail=False)
BIP['E13'] = mirror(13, 5, [8], 'bipartite', detail=False)
BIP['E18'] = mirror(18, 6, [12], 'bipartite', detail=False)
BIP['E25'] = mirror(25, 7, [18], 'bipartite', detail=False)
BIP['E38'] = mirror(38, 8, [30], 'bipartite', detail=False)
P('\nstandard against bipartite order, per mirror: squared projections equal root by root / as a multiset; (T, m^2) on the links equal root by root / as a multiset:')
for kk in ALL:
    a, b = ALL[kk], BIP[kk]
    P('   %-5s' % kk, all(a[0][r] == b[0][r] for r in ROOTS), sorted(a[0].values()) == sorted(b[0].values()),
      all(a[1][r][:2] == b[1][r][:2] for r in ROOTS), sorted(v[:2] for v in a[1].values()) == sorted(v[:2] for v in b[1].values()))

# each root with its own mirror
P('\n================ each root read through the mirror of its own storey (standard order) ================')
OWN = {3: 'E9/3', 4: 'E9/4', 5: 'E13', 6: 'E18', 7: 'E25', 8: 'E38'}
for s in range(3, 9):
    nr, vals = ALL[OWN[s]]; L = [r for r in ROOTS if ST[r] == s]
    P('  storey %d through %s: squared projection %s; T values %s; m^2 values %s' % (s, OWN[s], cnt(Counter(nr[r] for r in L)),
      sorted({vals[r][0] for r in L}), sorted({vals[r][1] for r in L})))
P('  older labels, copy -> own mirror: copy 1 E18, copy 2 E25, copies 3 and 4 E38; (T, m^2) of e, nu, d(colours), u(colours) through the own mirror:')
for c, key in ((1, 'E18'), (2, 'E25'), (3, 'E38'), (4, 'E38')):
    nr, vals = ALL[key]
    for kd in ('nu', 'e', 'd', 'u', 'e^c', 'd^c', 'u^c', 'nu^c'):
        P('     copy %d %-5s via %s: n = %s ; (T, m^2) = %s' % (c, kd, key, [str(nr[r]) for r in ROOTS if old[r].kind == kd and old[r].generation == c],
          ['(%s, %s) ~ (%.4f, %.4f)' % (vals[r][0], vals[r][1], float(vals[r][0]), float(vals[r][1])) for r in ROOTS if old[r].kind == kd and old[r].generation == c]))

# ------------------------------------------------------------------ STEP 4: a guide only
P('\n================ STEP 4 (GUIDE ONLY, nothing chosen by it) ================')
def lam(n):
    co = np.zeros(n + 2); co[0] = 1; co[2] -= 1; co[3] -= 1          # x^(n+1) - x^(n-1) - x^(n-2) + x^3 + x^2 - 1
    co[n + 1 - 3] += 1; co[n + 1 - 2] += 1; co[n + 1] -= 1
    return max(abs(z) for z in np.roots(co))
LAM = {n: lam(n) for n in range(10, 39)}
P('spectral radius of the turn of E_n (CRY-330, CRY-552): E10 %.6f, E12 %.6f, E13 %.6f, E18 %.6f, E25 %.6f, E38 %.6f; plastic number 1.324718' % tuple(LAM[n] for n in (10, 12, 13, 18, 25, 38)))
for N, dd in ((13, 1), (18, 6), (25, 13), (38, 26)):
    prod = math.prod(LAM[n] for n in range(13, N + 1))
    P('   mirror E%d, %2d storeys above E12: product of the radii of E13..E%d = %.4g; there and back (squared) = %.4g; lambda_N^d = %.4g' % (N, dd, N, prod, prod ** 2, LAM[N] ** dd))
g = {N: math.prod(LAM[n] for n in range(13, N + 1)) for N in (13, 18, 25, 38)}
P('   ratios between mirrors, one way: E25/E18 %.4g, E38/E25 %.4g, E38/E18 %.4g; there and back: %.4g, %.4g, %.4g' % (g[25] / g[18], g[38] / g[25], g[38] / g[18], (g[25] / g[18]) ** 2, (g[38] / g[25]) ** 2, (g[38] / g[18]) ** 2))
PD = os.path.join(ROOT, 'sims/run1926/pdg')
def pdgval(f, desc):
    dj = json.load(open(os.path.join(PD, f + '.json')))
    for p in dj['summaries']['properties']:
        if p['description'] == desc:
            v = p['pdg_values'][0]; sc = {'MeV': 1.0, 'GeV': 1000.0}[v['unit']]
            return v['value'] * sc, v['error_positive'] * sc
MEAS = {'u': pdgval('Q002', 'u-QUARK MASS'), 'c': pdgval('Q004', 'c-QUARK MASS'), 't': pdgval('Q007', 't-Quark Mass (Direct Measurements)'),
        'd': pdgval('Q001', 'd-QUARK MASS'), 's': pdgval('Q003', 's-QUARK MASS'), 'b': pdgval('Q005', 'b-QUARK MASS'),
        'e': pdgval('S003', 'e MASS'), 'mu': pdgval('S004', 'mu MASS'), 'tau': pdgval('S035', 'tau MASS')}
P('measured masses in MeV (sims/run1926/pdg/*.json, value and error as in the files; quark masses in the files\' own schemes):', {k_: ('%.6g' % v[0], '%.2g' % v[1]) for k_, v in MEAS.items()})
for a, b in (('mu', 'e'), ('tau', 'mu'), ('tau', 'e'), ('c', 'u'), ('t', 'c'), ('t', 'u'), ('s', 'd'), ('b', 's'), ('b', 'd')):
    ra = MEAS[a][0] / MEAS[b][0]; er = ra * math.hypot(MEAS[a][1] / MEAS[a][0], MEAS[b][1] / MEAS[b][0])
    P('   m_%s / m_%s = %.5g +- %.2g ; ln = %.3f ; squared %.4g' % (a, b, ra, er, math.log(ra), ra * ra))
P('   ln of the mirror ratios one way: E25/E18 %.3f, E38/E25 %.3f, E38/E18 %.3f (twice that there and back)' % (math.log(g[25] / g[18]), math.log(g[38] / g[25]), math.log(g[38] / g[18])))
# ------------------------------------------------------------------ addendum: blind roots by storey; the five e^c of the tick's labels
P('\n================ ADDENDUM ================')
for key, k in (('E9/3', 3), ('E9/4', 4), ('E13', 5), ('E18', 6), ('E25', 7), ('E38', 8)):
    for nm, D in (('standard', ALL), ('bipartite', BIP)):
        z = Counter(ST[r] for r in ROOTS if D[key][0][r] == 0)
        P('   %-5s %-9s: roots the mirror does not see (zero projection) by storey: %s ; any at or below the own storey %d: %s' % (key, nm, dict(sorted(z.items())), k, any(s_ <= k for s_ in z)))
ec = sorted((r for r in ROOTS if tk[r].kind == 'e^c'), key=lambda r: ST[r])
P('the five e^c of the tick\'s labels (count class (24, 6)), by storey:')
for r in ec: P('   storey %d, %s: root %s ; older label %s copy %s' % (ST[r], places(r), r, old[r].kind, old[r].generation))
P('   successive differences are simple roots:', [tuple(b_ - a_ for a_, b_ in zip(ec[i], ec[i + 1])) for i in range(4)])
P('   squared projection of each (rows: storey 4..8) on each mirror (columns E9/3, E9/4, E13, E18, E25, E38), standard order:')
for r in ec: P('     ', [str(ALL[key][0][r]) for key in ALL])
P('   (T, m^2) returned on the links, same layout:')
for r in ec: P('     ', ['(%s, %s)' % ALL[key][1][r][:2] for key in ALL])
P('   bipartite order, squared projection:')
for r in ec: P('     ', [str(BIP[key][0][r]) for key in BIP])
P('   bipartite order, (T, m^2):')
for r in ec: P('     ', ['(%s, %s)' % BIP[key][1][r][:2] for key in BIP])
for kd in ('L', 'Q', 'u^c', 'd^c', 'nu^c/singlet'):
    P('   tick\'s labels, kind %-13s: storeys of the roots at each place set:' % kd, {pl: sorted(ST[r] for r in ROOTS if tk[r].kind == kd and places(r) == pl) for pl in sorted({places(r) for r in ROOTS if tk[r].kind == kd})} if kd == 'u^c' else cnt(Counter(ST[r] for r in ROOTS if tk[r].kind == kd)))
from physics.tick import tick_matrix, rings
Wm = tick_matrix(STANDARD_ORDER); RG = rings(STANDARD_ORDER)
P('the tick W (standard order) has', len(RG), 'rings of roots, lengths', cnt(Counter(len(g_) for g_ in RG)))
for key in ALL:
    P('   %-5s squared projection constant on each ring of the tick: standard order %s, bipartite order %s ; (T, m^2) constant on each ring: standard %s ; m^2 alone: %s' % (key,
      all(len({ALL[key][0][r] for r in g_}) == 1 for g_ in RG), all(len({BIP[key][0][r] for r in g_}) == 1 for g_ in RG),
      all(len({ALL[key][1][r][:2] for r in g_}) == 1 for g_ in RG), all(len({ALL[key][1][r][1] for r in g_}) == 1 for g_ in RG)))
for key in ALL:
    tt = defaultdict(set)
    for r in ROOTS: tt[tk[r].kind].add(ALL[key][0][r])
    P('   %-5s squared projection a function of the tick\'s kind alone: %s ; values per kind: %s' % (key, all(len(v) == 1 for v in tt.values()), {k_: sorted(str(z) for z in v) for k_, v in sorted(tt.items()) if k_ in ('L', 'Q', 'u^c', 'd^c', 'e^c')}))
open(os.path.join(HERE, 'out.txt'), 'w').write('\n'.join(LOG) + '\n')
json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
