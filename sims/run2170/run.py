"""run2170: the tower inside itself, shifted by nine.  E_n > E8 + E_(n-9) + line for n = 9..40: the statement, other
pairs (a, b), the chain, the turn against the splitting, and what sits at E18, E19, E20, E21, E25/26, E30, E38.
Exact integers / Fractions / sympy (floats only for digits of lambda and for signatures, said where used).
Run: PYTHONPATH=. .venv/bin/python sims/run2170/run.py > sims/run2170/out.txt
"""
import sys, os, json, itertools, collections, time
from fractions import Fraction as Fr
from math import isqrt, gcd
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
import numpy as np
import sympy as sp
from physics import e8, tick, spacetime

RES = {}; FAILS = []; T0 = time.time()
def check(key, cond, detail=''):
    print(('OK   ' if cond else 'FAIL ') + key + ((' | ' + str(detail)) if detail != '' else ''), flush=True)
    RES[key] = {'ok': bool(cond), 'detail': str(detail)}
    if not cond: FAILS.append(key)
def note(key, val):
    print('     ' + key + ' : ' + str(val), flush=True); RES[key] = {'note': str(val)}
def say(*a): print(*a, flush=True)

NMAX = 40
THETA = tuple(int(v) for v in e8.THETA)
# ---------------------------------------------------------------- helpers
def q(a, b): return sum(x * y for x, y in zip(a, b)) - sum(a) * sum(b)      # the links' lattice Z^k
def add(a, b, c=1): return tuple(x + c * y for x, y in zip(a, b))
def scal(c, a): return tuple(c * x for x in a)
def unit(j, k): return tuple(int(i == j) for i in range(k))
def lin(cs, vs):
    out = [0] * len(vs[0])
    for c, v in zip(cs, vs):
        if c:
            for i, x in enumerate(v): out[i] += c * x
    return tuple(out)
def prim(v):
    g = 0
    for x in v: g = gcd(g, abs(x))
    return tuple(x // g for x in v), g
def gram(B, form=q): return [[form(a, b) for b in B] for a in B]
def idet(M):
    """fraction-free (Bareiss) determinant of an integer matrix."""
    A = [list(map(int, r)) for r in M]; n = len(A)
    if n == 0: return 1
    sign = 1; prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            p = next((i for i in range(k + 1, n) if A[i][k] != 0), None)
            if p is None: return 0
            A[k], A[p] = A[p], A[k]; sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]
def signature(G):
    """(positive, negative, zero) by floating eigenvalues of a small integer matrix (digits; used for display and sign checks)."""
    w = np.linalg.eigvalsh(np.array(G, dtype=float))
    return (int((w > 1e-8).sum()), int((w < -1e-8).sum()), int((abs(w) <= 1e-8).sum()))
def int_kernel(rows, n):
    """saturated Z-basis of {x in Z^n : row.x = 0 for every row} (integer column reduction; from run 2168)."""
    A = [list(map(int, r)) for r in rows]
    U = [[int(i == j) for j in range(n)] for i in range(n)]
    col = 0
    for i in range(len(A)):
        while True:
            nz = [j for j in range(col, n) if A[i][j] != 0]
            if len(nz) <= 1: break
            nz.sort(key=lambda j: abs(A[i][j])); p = nz[0]
            for j in nz[1:]:
                f = A[i][j] // A[i][p]
                for row in A: row[j] -= f * row[p]
                for row in U: row[j] -= f * row[p]
        nz = [j for j in range(col, n) if A[i][j] != 0]
        if nz:
            p = nz[0]
            for row in A: row[col], row[p] = row[p], row[col]
            for row in U: row[col], row[p] = row[p], row[col]
            col += 1
    return [tuple(U[i][j] for i in range(n)) for j in range(col, n)]
def perp(vecs, basis, form=q):
    """saturated basis of {x in span_Z(basis) : <x, v> = 0 for v in vecs}."""
    kc = int_kernel([[form(v, b) for b in basis] for v in vecs], len(basis))
    return [lin(kv, basis) for kv in kc]
def divisor(v, basis, form=q):
    g = 0
    for b in basis: g = gcd(g, abs(form(v, b)))
    return g
def cartanE(m): return [list(r) for r in spacetime.cartan(m)]
def reduce2(G):
    """Gauss reduction of a positive binary form [[a,b],[b,c]]."""
    a, b, c = G[0][0], G[0][1], G[1][1]
    while True:
        if a > c: a, c = c, a
        k = round(Fr(b, a)); b -= k * a; c = c - 2 * k * (b + k * a) + k * k * a   # c' = c - 2k b_old + k^2 a, b_old = b + k a
        if a <= c: break
    return [[a, abs(b)], [abs(b), c]]

def simple_system(links):
    """E_m, m = k - 1, orthogonal to t = 3N - (k-1)(l_1 + l_2) in the span of k null links l (mutual product -1).
    Returns (nodes in the numbering of E_m: 1-3-4-5-..-m, 2 on 4;  t)."""
    k = len(links); l = [None] + list(links)
    N = lin([1] * k, links)
    t = add(scal(3, N), add(l[1], l[2]), -(k - 1)) if k >= 2 else scal(3, N)
    if k < 2: return [], t
    if k == 2: return [add(l[1], l[2], -1)], t
    if k == 3: return [add(l[1], l[2], -1), add(l[1], scal(2, l[3]), -1)], t     # not a diagram: Gram [[2,1],[1,4]]
    nodes = {1: add(l[1], l[2], -1), 2: add(l[k - 1], l[k], -1), 3: add(add(l[k - 1], l[k]), l[1], -1)}
    if k >= 5: nodes[4] = add(l[k - 2], l[k - 1], -1)
    for i in range(1, k - 4): nodes[4 + i] = add(l[k - 2 - i], l[k - 1 - i], -1)
    return [nodes[i] for i in range(1, k)], t
def next_links(nodes):
    """the null links of the E_m given by its simple system (m >= 9): n'_1 = -(node 9 + theta'), n'_j = n'_(j-1) - node_(8+j)."""
    m = len(nodes); th = lin(THETA, nodes[:8]); out = [scal(-1, add(nodes[8], th))]
    for j in range(2, m - 7): out.append(add(out[-1], nodes[8 + j - 1], -1))
    return out

# ================================================================ 0. the model
say('== 0. the links from physics, n = 9..%d' % NMAX)
ok0 = True
for n in range(9, NMAX + 1):
    Cn = np.array(spacetime.cartan(n), dtype=np.int64); L = np.array(spacetime.null_links(n), dtype=np.int64)
    G = L @ Cn @ L.T; k = n - 8
    ok0 &= (G == np.eye(k, dtype=np.int64) - 1).all() and not (L @ Cn)[:, :8].any()
check('0a core: for n = 9..40 the k = n - 8 links have Gram delta_ij - 1 and are orthogonal to the first E8; M_n = Z^k with <a,b> = a.b - AB', ok0)
check('0b det M_n = 9 - n for n = 10..40 (so E_n = E8 + M_n with no glue)', all(idet(gram([unit(j, n - 8) for j in range(n - 8)])) == 9 - n for n in range(10, NMAX + 1)))

# ================================================================ 1. the statement
say('\n== 1. t-perp in M_n is E_(n-9)')
rows1 = []; ok1 = True; okidx = True; oksig = True
for n in range(12, 61):
    k = n - 8; links = [unit(j, k) for j in range(k)]
    S, t = simple_system(links); m = n - 9
    t0, g = prim(t)
    G = gram(S)
    okG = (G == cartanE(m)) and all(q(t, s) == 0 for s in S)
    ell = (2, 2) + (1,) * (k - 2)                       # <t, a> = -(k-1) ell.a
    full = abs(idet([list(s) for s in S] + [list(unit(2, k))])) == 1      # S and n_3 (ell = 1) are a basis of Z^k: S spans ker ell
    dG = idet(G)
    idx = abs(sum(x * y for x, y in zip(ell, t0)))      # index of (t-perp + Z t0) in M_n
    okidx &= (idx == abs(n - 18) // gcd(n - 9, 3)) and (g == gcd(n - 9, 3)) and (q(t0, t0) == (n - 9) * (n - 18) // g ** 2) and ((9 - n) * idx ** 2 == dG * q(t0, t0)) and dG == 18 - n
    sg = signature(G) if n <= NMAX else None
    if n <= NMAX: oksig &= (sg == ((m, 0, 0) if n < 18 else ((8, 0, 1) if n == 18 else (m - 1, 1, 0))))
    ok1 &= okG and full
    if n <= NMAX: rows1.append((n, 'E%d' % m, dG, q(t0, t0), g, idx, sg))
check('1a for every n = 12..60: the simple system n_1-n_2, n_(k-1)+n_k-n_1, n_(k-1)-n_k, n_(k-2)-n_(k-1), .., n_3-n_4 is orthogonal to t, has the Cartan matrix of E_(n-9) = T(2,3,n-12) (physics.spacetime.cartan), and spans ALL of t-perp = {2(a_1+a_2)+a_3+..+a_k = 0}', ok1)
check('1b bookkeeping for n = 12..60: det(t-perp) = 18 - n; t_0 = t/gcd(n-9,3) primitive, <t_0,t_0> = (n-9)(n-18)/gcd^2; index of E8 + E_(n-9) + Z t_0 in E_n = |n-18|/gcd(n-9,3); (9-n) index^2 = (18-n) <t_0,t_0>', okidx)
check('1c signature of t-perp (digits): positive for n < 18, one null direction at n = 18, Lorentzian (n-10, 1) for n >= 19', oksig)
say('     n : t-perp, det, <t0,t0>, gcd, index, signature (+,-,0)')
for r in rows1: say('     %2d : %-4s det %3d  <t0,t0> %4d  g %d  index %2d  %s' % r)
RES['rows1'] = [list(map(str, r)) for r in rows1]
# the small storeys
S10, t10 = simple_system([unit(j, 2) for j in range(2)]); S11, t11 = simple_system([unit(j, 3) for j in range(3)])
P11 = perp([t11], [unit(j, 3) for j in range(3)])
check('1d small storeys: n = 10: t-perp = A1 (one root n_1 - n_2, det 2); n = 11: t-perp has Gram [[2,1],[1,4]], det 7 = 9 - 2, ONE pair of roots: the lattice K-perp of rank 2, not the latch A1 x A1 (det 4)',
      gram(S10) == [[2]] and gram(S11) == [[2, 1], [1, 4]] and abs(idet(gram(P11))) == 7 and q(t11, t11) == -14 and q(t10, t10) == -8,
      'n = 9: M_9 = Z n_1, null, nothing orthogonal but itself')
# rapidity between the two time axes N and t
rap = []
okr = True
for n in range(10, 18):
    k = n - 8; N = (1,) * k; _, t = simple_system([unit(j, k) for j in range(k)])
    c2 = Fr(q(t, N) ** 2, q(t, t) * q(N, N)); okr &= (c2 == Fr((k + 2) ** 2, k * (10 - k))); rap.append((n, str(c2)))
check('1e the two time axes N and t (both time-like for n = 10..17): cosh^2(eta) = <t,N>^2 / (<t,t><N,N>) = (k+2)^2 / (k(10-k)), k = n - 8', okr, rap)

# ---------------------------------------------------------------- other pairs: E_a on the first a nodes
say('\n== 1f. other pairs (a, b), a + b = n - 1, E_a = the first a nodes (a = 3..8)')
# model: E_n = K-perp in Z^(n,1) (h^2 = -1, e_i^2 = +1), K = 3h + sum e_i; simple roots e_i - e_(i+1), h - e_1 - e_2 - e_3
def kmodel_roots(n):
    def vec(hc, es):
        v = [hc] + [0] * n
        for i, c in es: v[i] = c
        return tuple(v)
    nd = {1: vec(0, [(1, 1), (2, -1)]), 3: vec(0, [(2, 1), (3, -1)]), 4: vec(0, [(3, 1), (4, -1)]), 2: vec(1, [(1, -1), (2, -1), (3, -1)])}
    for j in range(5, n + 1): nd[j] = vec(0, [(j - 1, 1), (j, -1)])
    return [nd[i] for i in range(1, n + 1)]
def qK(u, v): return -u[0] * v[0] + sum(x * y for x, y in zip(u[1:], v[1:]))
okK = all(gram(kmodel_roots(n), qK) == cartanE(n) for n in (8, 12, 17, 25))
check('1f the model: the vectors e_i - e_(i+1), h - e_1 - e_2 - e_3 of Z^(n,1) have the Cartan matrix of E_n in core\'s numbering (n = 8, 12, 17, 25); the complement of the first a nodes is C(a,n) = {(c; y) in Z x Z^(n-a) : sum y = (9-a) c}, <,> = y.y\' - (9-a) c c\' (by hand; a = 8: the links, y = coefficients)', okK)
def sols(m, s, qq):
    out = []
    def rec(pre, m_, s_, q_):
        if m_ == 0:
            if s_ == 0 and q_ == 0: out.append(tuple(pre))
            return
        if s_ * s_ > m_ * q_: return
        b = isqrt(q_)
        for x in range(-b, b + 1): rec(pre + [x], m_ - 1, s_ - x, q_ - x * x)
    rec([], m, s, qq)
    return out
def croots(s, m, cmax):
    out = []
    for c in range(-cmax, cmax + 1):
        for y in sols(m, s * c, 2 + s * c * c): out.append((c,) + y)
    return out
def qC(s):
    return lambda u, v: sum(x * y for x, y in zip(u[1:], v[1:])) - s * u[0] * v[0]
def find_diagram(s, m, cmax, Cm, allowed, order, cap_s=90, sortfirst=None):
    """search roots of C (m coordinates, |c| <= cmax) for vectors with Gram Cm (nodes 1..len(Cm)); allowed[node] a predicate.
    Returns (solution or None, exhausted?, number of roots)."""
    R = croots(s, m, cmax); N = len(R)
    if N == 0: return None, True, 0
    A = np.array(R, dtype=np.int32)
    masks0 = []; masks1 = []
    for lo in range(0, N, 2000):
        P = A[lo:lo + 2000, 1:] @ A[:, 1:].T - s * np.outer(A[lo:lo + 2000, 0], A[:, 0])
        for row in P:
            masks0.append(int.from_bytes(np.packbits(row == 0, bitorder='little').tobytes(), 'little'))
            masks1.append(int.from_bytes(np.packbits(row == -1, bitorder='little').tobytes(), 'little'))
    def mask_of(pred):
        b = np.array([pred(r) for r in R], dtype=bool)
        return int.from_bytes(np.packbits(b, bitorder='little').tobytes(), 'little')
    am = {nd: mask_of(allowed.get(nd, lambda r: True)) for nd in order}
    if sortfirst is not None:
        am[order[0]] &= mask_of(sortfirst)
    tstart = time.time(); chosen = {}; state = {'exh': True}
    def rec(d):
        if d == len(order): return True
        if time.time() - tstart > cap_s: state['exh'] = False; return False
        nd = order[d]; cand = am[nd]
        for u, iu in chosen.items():
            cc = Cm[nd - 1][u - 1]
            cand &= masks1[iu] if cc == -1 else masks0[iu]
            if not cand: return False
        while cand:
            lb = cand & -cand; i = lb.bit_length() - 1; cand ^= lb
            chosen[nd] = i
            if rec(d + 1): return True
            del chosen[nd]
            if not state['exh']: return False
        return False
    okf = rec(0)
    sol = [R[chosen[nd]] for nd in range(1, len(Cm) + 1)] if okf else None
    return sol, state['exh'], N
fam = {}
C6 = cartanE(6)
for a in range(3, 9):
    s = 9 - a; found = None; info = []
    for cmax in (1, 2):
        allowed = {nd: (lambda r: r[7] == 0) for nd in range(1, 6)}; allowed[6] = (lambda r: r[7] == -1)
        srt = lambda r: all(r[i] >= r[i + 1] for i in range(1, 6))
        sol, exh, Nr = find_diagram(s, 7, cmax, C6, allowed, [4, 5, 6, 2, 3, 1], cap_s=60, sortfirst=srt)
        info.append('|c| <= %d: %d roots, %s' % (cmax, Nr, 'FOUND' if sol else ('none, exhausted' if exh else 'none within 60 s')))
        if sol: found = sol; break
    fam[a] = found
    note('1g a = %d (9 - a = %d): a stable family E_a + E_b, b >= 6 (six core nodes on seven coordinates, then y_i - y_(i+1)): ' % (a, s) + '; '.join(info), found)
pairs = collections.defaultdict(dict)       # n -> {(a, b): index}
okfam = True; famrows = []
for a, core in fam.items():
    if core is None: continue
    s = 9 - a; form = qC(s)
    for n in range(a + 7, NMAX + 1):
        b = n - a; bp = b - 1
        nodes = [tuple(v) + (0,) * (b - 7) for v in core]
        for i in range(7, b): nodes.append((0,) + tuple(1 if j == i - 1 else (-1 if j == i else 0) for j in range(b)))
        G = gram(nodes, form); okfam &= (G == cartanE(bp))
        basisC = int_kernel([[-s] + [1] * b], b + 1)                   # sum y - s c = 0
        okfam &= all(form(v, (1,) + (0,) * b) * 0 == 0 for v in nodes) and all(sum(v[1:]) == s * v[0] for v in nodes)
        dC = idet(gram(basisC, form)); okfam &= (dC == s * (9 - n))
        tl = perp(nodes, basisC, form)
        if len(tl) != 1: okfam = False; continue
        tau = tl[0]; t2 = form(tau, tau)
        if bp == 9:
            pairs[n][(a, bp)] = 'degenerate (E9; tau null)' if t2 == 0 else '?'
            continue
        i2 = Fr(s * (9 - bp) * t2, 9 - n)
        okfam &= (i2.denominator == 1 and isqrt(int(i2)) ** 2 == int(i2))
        pairs[n][(a, bp)] = isqrt(int(i2))
        if n in (17, 20, 21, 25, 30, 38): famrows.append((a, n, bp, t2, isqrt(int(i2))))
BETA = {8: 3, 7: 2, 4: 1}
okform = all(isinstance(ix, int) and ix == (9 - a) * abs(n - 10 - a) // gcd(n - 9, BETA[a] * (9 - a)) for n, d in pairs.items() for (a, b), ix in d.items() if a in BETA and b != 9)
check('1g index of E_a + E_(n-1-a) + Z tau in E_n on the three families: s |n - 10 - a| / gcd(n - 9, beta s), s = 9 - a, (s, beta) = (1, 3), (2, 2), (5, 1): the solutions of s (beta^2 + 1) = 10', okform)
check('1g every family found extends to all n <= 40: Gram of the b - 1 = n - a - 1 vectors is the Cartan matrix of E_(n-a-1); det C(a,n) = (9-a)(9-n); index^2 = (9-a)(9-b)<tau,tau>/(9-n) a square', okfam,
      'samples (a, n, b, <tau,tau>, index): %s' % famrows)
# small partners b = 3..8 without the family constraint (sporadic pairs), E_a standard
spor = {}
for a in range(3, 9):
    s = 9 - a
    for bp in range(3, 9):
        n = a + bp + 1
        if n < 12: continue
        cm = 2 if bp <= 5 else 1
        Cm = cartanE(bp); order = [4, 2, 3, 1, 5, 6, 7, 8][:bp] if bp >= 4 else [1, 3, 2]
        srt = lambda r: all(r[i] >= r[i + 1] for i in range(1, bp + 1))
        sol, exh, Nr = find_diagram(s, bp + 1, cm, Cm, {}, order, cap_s=25, sortfirst=srt)
        spor[(a, bp)] = ('found' if sol else ('none (box |c| <= %d exhausted)' % cm if exh else 'none within 25 s (|c| <= %d)' % cm))
        if sol:
            form = qC(s); basisC = int_kernel([[-s] + [1] * (bp + 1)], bp + 2)
            tau = perp(sol, basisC, form)[0]; i2 = Fr(s * (9 - bp) * form(tau, tau), 9 - n)
            idx = isqrt(int(i2)) if i2.denominator == 1 and i2 >= 0 and isqrt(int(i2)) ** 2 == int(i2) else str(i2)
            pairs[n].setdefault((a, bp), idx)
            pairs[n].setdefault((bp, a), idx)
say('     1h partners b = 3..8 of the standard E_a, searched without the family layout (n = a + b + 1 >= 12):')
for a in range(3, 9): say('        a = %d: ' % a + ', '.join('b=%d %s' % (bp, spor[(a, bp)]) for bp in range(3, 9) if (a, bp) in spor))
RES['sporadic'] = {str(k_): v for k_, v in spor.items()}
say('     1i pairs (a, b) found per storey, with index (a = the summand on the first a nodes or its partner):')
for n in range(12, NMAX + 1):
    say('        n = %2d: ' % n + ', '.join('(%d,%d) idx %s' % (a, b, ix) for (a, b), ix in sorted(pairs[n].items(), key=lambda kv: (-kv[0][0], kv[0][1]))))
RES['pairs'] = {n: {str(k_): str(v) for k_, v in d.items()} for n, d in pairs.items()}

# ================================================================ 2. the chain
say('\n== 2. the chain E_n > E8 + E_(n-9) > E8 + E8 + E_(n-18) > ...')
x = sp.symbols('x')
def Pn(n): return sp.cancel((x ** (n - 2) * (x ** 3 - x - 1) + x ** 3 + x ** 2 - 1) / (x - 1))
CYC = [(2, 1), (3, 3), (5, 4), (8, 5), (12, 6), (18, 7), (30, 8)]   # (h, storey whose turn has Coxeter number h); A2 x A1: 6 = lcm(2,3)
def returns(n):
    out = []
    for h in (2, 3, 5, 8, 12, 18, 30):
        if sp.rem(sp.Poly(Pn(n), x), sp.Poly(sp.cyclotomic_poly(h, x), x)).is_zero: out.append(h)
    return out
NAMES = {1: 'E1 = A1 (the chronon)', 2: 'rank 2, det 7 (K-perp; not the latch)', 3: 'E3 = A2+A1 (the triangle)', 4: 'E4 = A4 (the hub)', 5: 'E5 = D5 (the four)',
         6: 'E6 (the sixteen)', 7: 'E7 (the families)', 8: 'E8 (a holon)', 9: 'E9 (affine: a stack)'}
chain = {}; okchain = True; tab = []
for n in range(9, NMAX + 1):
    k = n - 8; links = [unit(j, k) for j in range(k)]
    storeys = [n]; E8s = []; ts = []; m = n; cur = links; final = None; idxprod = 1; degenerate = False
    while m >= 10:
        S, t = simple_system(cur); t0, g = prim(t)
        mm = m - 9
        okchain &= all(q(t0, s_) == 0 for s_ in S) and all(q(v, e) == 0 for B in E8s for e in B for v in S + [t0]) and all(q(t0, tt) == 0 for tt in ts)
        if mm >= 3: okchain &= (gram(S) == cartanE(mm))
        ts.append(t0)
        if m == 18: degenerate = True
        elif m == 10: idxprod *= 2            # k = 2: the form 2(a_1+a_2) takes even values only; t-perp = A1, index 2
        else: idxprod *= abs(m - 18) // gcd(m - 9, 3)
        m = mm; storeys.append(m)
        if m >= 10:
            E8s.append(S[:8]); cur = next_links(S)
            okchain &= gram(cur) == [[int(i == j) - 1 for j in range(len(cur))] for i in range(len(cur))] and all(q(l, e) == 0 for l in cur for e in S[:8])
        else:
            final = S
    if final is None: final = []          # n = 9
    gens = [e for B in E8s for e in B] + final + ts
    if n == 9: idx = 1
    elif degenerate:
        idx = None; okchain &= (sp.Matrix([list(v) for v in gens]).rank() == k - 1)      # the null t_0 lies in the E9: no finite index
    else:
        d = idet(gram(gens)); i2 = Fr(d, 9 - n); idx = isqrt(int(i2)); okchain &= (i2.denominator == 1 and idx * idx == i2 and idx == idxprod)
    r = m; j = len(ts)
    n_e8_chain = 1 + len(E8s) + (1 if r in (8, 9) and n > 9 else 0)
    # the rest: orthogonal to every E8 of the chain inside M_n
    allE8 = list(E8s) + ([final[:8]] if r in (8, 9) and n > 9 else [])
    Rb = perp([e for B in allE8 for e in B], links) if allE8 else links
    GR = gram(Rb); dR = idet(GR); sgR = signature(GR)
    okchain &= (dR == 9 - n)
    chain[n] = dict(storeys=storeys, r=r, j=j, idx=idx, E8s=allE8, ts=ts, final=final, rest=Rb, links_last=cur)
    tab.append((n, n_e8_chain, (n - 1) // 8, int(9 in storeys or 18 in storeys or 27 in storeys or 36 in storeys), int(12 in storeys or 21 in storeys or 30 in storeys or 39 in storeys),
                r, ' > '.join(map(str, storeys)), 'none' if idx is None else idx, len(Rb), dR, sgR, returns(n)))
check('2a the chain by explicit vectors for every n = 9..40: at each step the simple system has the Cartan matrix of E_(m-9), the new links (n\'_1 = -(node 9 + theta\'), n\'_j = n\'_(j-1) - node_(8+j)) are null with products -1 and orthogonal to the E8 just split off; everything orthogonal to all earlier E8s and lines; index of the whole sum = product of |m-18|/gcd(m-9,3) over the steps (2 for the step 10 > 1); rest of the E8s has det 9 - n', okchain)
say('      n | E8s (chain) | E8s (most, run 2168) | storeys = 0 mod 9 in chain | storey = 3 mod 9 (12, 21, 30, 39) in chain | remainder r | chain | index | rest of the E8s: rank, det, signature | returns of the turn (h)')
for r_ in tab: say('     %2d |  %d  |  %d  |  %d  |  %d  | E%d | %-22s | %-4s | rank %2d det %3d %s | %s' % r_)
RES['table2'] = [list(map(str, r_)) for r_ in tab]
note('2b remainder storey r = n - 9 floor((n-1)/9) in 1..9', {r_: NAMES[r_] for r_ in range(1, 10)})
ret_first = {h: k_ + h for h, k_ in [(5, 4), (8, 5), (12, 6), (18, 7), (30, 8)]}
check('2c three lists: returns of the turn n = k + h_k = 9, 13, 18, 25, 38 (remainders by nine: 9, 4, 9, 7, 2: equal to k only at 25, because 18 = 2 x 9); most E8s jumps at n = 1 mod 8 (17, 25, 33); the chain adds an E8 at n = 8 mod 9 (17, 26, 35). E38: chain 38 > 29 > 20 > 11 > 2, same class as 11, 20, 29',
      sorted(ret_first.values()) == [9, 13, 18, 25, 38] and [((v - 1) % 9) + 1 for v in sorted(ret_first.values())] == [9, 4, 9, 7, 2] and chain[38]['storeys'] == [38, 29, 20, 11, 2])

# ================================================================ 3. the turn
say('\n== 3. the turn against the splitting')
A_ = x ** 3 - x - 1; B_ = x ** 3 + x ** 2 - 1
def cox_matrix(n, order=None):
    Cn = sp.Matrix(spacetime.cartan(n)); T = sp.eye(n)
    if order is None: order = [9 if i == 0 else i for i in tick.STANDARD_ORDER] + list(range(10, n + 1))
    for i in order:
        e = sp.zeros(n, 1); e[i - 1] = 1
        T = (sp.eye(n) - e * (e.T * Cn)) * T
    return T, Cn
okP = True
for n in (9, 10, 12, 13, 17, 18, 21, 25, 26):
    T, Cn = cox_matrix(n); okP &= sp.expand(T.charpoly(x).as_expr() - Pn(n)) == 0
check('3a chi_n(x) = [x^(n-2)(x^3-x-1) + x^3+x^2-1]/(x-1) against the matrix of c_n (tick in the standard order, then s_10..s_n), n = 9, 10, 12, 13, 17, 18, 21, 25, 26 (CRY-774, CRY-1170)', okP)
okid = all(sp.expand(Pn(n) - x ** h * Pn(n - h) + B_ * sp.cancel((x ** h - 1) / (x - 1))) == 0 for n in range(12, 41) for h in (5, 8, 9, 12, 18, 30) if n - h >= 3)
check('3b the shift identity, for EVERY shift h (so nine is not special in it): chi_n = x^h chi_(n-h) - (x^3+x^2-1) (x^h - 1)/(x - 1); (x^h-1)/(x-1) is the turn of the chain A_(h-1). With h = 9: chi_n = x^9 chi_(n-9) - (x^3+x^2-1) Phi_3 Phi_9', okid)
okedge = all(sp.expand(Pn(n) - Pn(8) * sp.cancel((x ** (n - 7) - 1) / (x - 1)) + x * Pn(7) * sp.cancel((x ** (n - 8) - 1) / (x - 1))) == 0 for n in range(10, 41))
check('3c the diagram\'s own identity (cut the edge 8-9; textbook, from memory): chi_n = chi_8 chi(A_(n-8)) - x chi_7 chi(A_(n-9)), n = 10..40', okedge)
g8 = [n for n in range(9, 41) if sp.degree(sp.gcd(sp.Poly(Pn(n), x), sp.Poly(Pn(8), x))) > 0]
g9 = {n: str(sp.factor(sp.gcd(Pn(n), Pn(n - 9)))) for n in range(12, 41) if sp.degree(sp.gcd(sp.Poly(Pn(n), x), sp.Poly(Pn(n - 9), x))) > 0}
note('3d storeys n = 9..40 where chi_8 = Phi_30 divides chi_n', g8)
note('3d common factor of chi_n and chi_(n-9), n = 12..40 (only where there is one)', g9)
check('3d chi_n is not chi_8 chi_(n-9) (x - 1): chi_n(1) = 9 - n is not 0; Phi_30 divides chi_n only at n = 38 (n <= 40); chi_n and chi_(n-9) share exactly Phi_3 when 3 | n, and nothing else',
      g8 == [38] and all((n % 3 == 0) == (n in g9) for n in range(12, 41)) and all(v == 'x**2 + x + 1' for v in g9.values()))
lam = {}
for n in range(10, 41):
    rts = sp.Poly(Pn(n), x).nroots(n=25, maxsteps=200); lam[n] = max(abs(complex(r_)) for r_ in rts)
note('3e growth per turn (digits): lambda_n, lambda_(n-9), ratio of the rapidities ln lambda_n / ln lambda_(n-9)',
     [(n, round(lam[n], 9), round(lam[n - 9], 9), round(float(np.log(lam[n]) / np.log(lam[n - 9])), 6)) for n in (19, 20, 21, 25, 26, 30, 38)])
# compression of c_n to the E_(n-9) part
comp = []; okcomp = True
for n in [12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 25, 26]:
    k = n - 8; m = n - 9
    T, Cn = cox_matrix(n); L = sp.Matrix(spacetime.null_links(n)).T            # n x k, columns the links in simple-root coordinates
    S, t = simple_system([unit(j, k) for j in range(k)])
    Sm = L * sp.Matrix([list(s_) for s_ in S]).T; tv = L * sp.Matrix(list(t))
    GS = Sm.T * Cn * Sm
    Cmp = GS.inv() * (Sm.T * Cn * (T * Sm))
    cpc = Cmp.charpoly(x).as_expr()
    same = sp.expand(cpc - Pn(m)) == 0
    isom = (Cmp.T * GS * Cmp == GS)
    integral = all(v.is_integer for v in Cmp)
    # largest subspace of V = E_(n-9) (x) Q kept by the turn
    W = sp.eye(m); steps = 0
    E8cols = sp.eye(n)[:, :8]
    while W.shape[1] > 0:
        img = T * Sm * W
        cond = sp.Matrix.vstack(E8cols.T * Cn * img, tv.T * Cn * img)
        # also the image must lie in the current W: project coordinates
        coords = GS.inv() * (Sm.T * Cn * img)
        if W.shape[1] < m:
            Wp = sp.Matrix.hstack(*W.T.nullspace()) if W.T.nullspace() else sp.zeros(m, 0)
            cond = sp.Matrix.vstack(cond, Wp.T * coords) if Wp.shape[1] else cond
        ns = cond.nullspace()
        if len(ns) == W.shape[1]: break
        W = W * sp.Matrix.hstack(*ns) if ns else sp.zeros(m, 0); steps += 1
    comp.append((n, 'same polynomial as c_%d' % m if same else 'different', 'isometry' if isom else 'not an isometry', 'integral' if integral else 'fractions', 'det %s' % Cmp.det(), 'kept subspace dim %d' % W.shape[1]))
    okcomp &= (not same) and (not isom) and W.shape[1] == 0 and abs(Cmp.det()) == sp.Rational(abs(2 * n - 27), abs(n - 18))
check('3f the turn c_n pushed back onto the E_(n-9) part (n = 12..17, 19..22, 25, 26): its polynomial is NOT chi_(n-9), it is not an isometry of E_(n-9), and no non-zero subspace of the E_(n-9) part is kept by the turn; |det| = |2n - 27| / |n - 18|', okcomp)
for c_ in comp: say('        n = %d: %s' % (c_[0], '; '.join(c_[1:])))
RES['compression'] = [list(map(str, c_)) for c_ in comp]

# ================================================================ 4. the islands
say('\n== 4. what sits at E18, E19, E20, E21, E25/26, E30, E38')
# E18
k = 10; links = [unit(j, k) for j in range(k)]
S18, t18 = simple_system(links); t0, g = prim(t18)
E8p = S18[:8]; dlt = add(S18[8], lin(THETA, E8p))
H = perp(E8p, links); GH = gram(H)
def null_lines(G):
    a, b, c = G[0][0], G[0][1], G[1][1]       # a x^2 + 2 b x y + c y^2 = 0
    out = []
    D = b * b - a * c; r = isqrt(D)
    if r * r != D: return out
    for sgn in (1, -1):
        if a != 0: v = (-b + sgn * r, a)
        elif sgn == 1: v = (1, 0)
        else: v = (c, -2 * b)
        out.append(prim(v)[0])
    return out
nl = [lin(v, H) for v in null_lines(GH)]
pr_n1 = [q(links[0], e) for e in E8p]
check('4a E18: t_0 = (-2,-2,1^8) is null, <t_0, M_18> = 3 Z, <t_0, n_j> = -6, -6, -3 (x8); t-perp is the affine E8 (Gram = Cartan of E9) and its null root node 9 + theta\' is +-t_0',
      t0 == (-2, -2) + (1,) * 8 and q(t0, t0) == 0 and divisor(t0, links) == 3 and [q(t0, l) for l in links] == [-6, -6] + [-3] * 8 and gram(S18) == cartanE(9) and dlt in (t0, scal(-1, t0)),
      'node 9 + theta\' = %s' % (dlt,))
check('4a E18 = E8 + E8\' + H exactly: H = the complement of both, rank 2, det -9, two null lines', idet(GH) == -9 and len(nl) == 2 and idet(gram(E8p + H)) == -9,
      'Gram of H = %s; null vectors %s with product %s and divisors in M_18: %s; H = U(3)? %s' % (GH, nl, q(nl[0], nl[1]), [divisor(v, links) for v in nl], all(v % 3 == 0 for r_ in GH for v in r_)))
uH = nl[1]; vH = None
for cs in itertools.product(range(-6, 7), repeat=2):
    w = lin(cs, H)
    if q(uH, w) == 3: vH = w; break
note('4a H in a basis (u, v), u null: [[0, 3], [3, c]] with c = <v,v> mod 6 (0 would be U(3))', ([[q(uH, uH), q(uH, vH)], [q(uH, vH), q(vH, vH)]], q(vH, vH) % 6))
note("4a the first stack's null direction n_1 against the second: <n_1, t_0>, its products with the simple roots of E8', norm of its part in E8'",
     (q(links[0], t0), pr_n1, str((sp.Matrix([pr_n1]) * sp.Matrix(gram(E8p)).inv() * sp.Matrix(pr_n1))[0, 0])))
# every link is a null direction of the first E8 (ten stacks E8 + Z n_j); the second E8' has the two null lines of H
# E19
k = 11; links = [unit(j, k) for j in range(k)]
S19, t19 = simple_system(links); t0, g = prim(t19); E8p = S19[:8]
Tp = perp([t0], links); U19 = perp(E8p + [t0], links)
check('4b E19 = E8 + E8\' + U + <10> exactly: t_0 = (-7,-7,3^9), <t_0,t_0> = 10, <t_0, M_19> = 10 Z; t-perp even unimodular (9,1) = E10\'s lattice; the complement of E8\' in it has Gram of det -1, even: U',
      q(t0, t0) == 10 and divisor(t0, links) == 10 and idet(gram(Tp)) == -1 and idet(gram(U19)) == -1 and all(q(v, v) % 2 == 0 for v in U19) and signature(gram(Tp)) == (9, 1, 0), 't_0 = %s, Gram of U part %s' % (t0, gram(U19)))
# E20: two holons and a (3,1) rest
def maj_reduce(B):
    """LLL of an integer basis with respect to the positive majorant |G| of its indefinite Gram (float LLL; returns an integer basis of the same lattice)."""
    G = np.array(gram(B), dtype=float); w, V = np.linalg.eigh(G); Gp = (V * abs(w)) @ V.T
    n_ = len(B); U = np.eye(n_, dtype=object).tolist()
    def gs():
        Gm = np.array([[sum(float(U[i][a_]) * Gp[a_][b_] * float(U[j][b_]) for a_ in range(n_) for b_ in range(n_)) for j in range(n_)] for i in range(n_)])
        mu = np.zeros((n_, n_)); d = np.zeros(n_)
        for i in range(n_):
            for j in range(i): mu[i][j] = (Gm[i][j] - sum(mu[i][l] * mu[j][l] * d[l] for l in range(j))) / d[j]
            d[i] = Gm[i][i] - sum(mu[i][l] ** 2 * d[l] for l in range(i))
        return mu, d
    kk = 1; it = 0
    while kk < n_ and it < 2000:
        it += 1; mu, d = gs()
        for j in range(kk - 1, -1, -1):
            r_ = int(round(mu[kk][j]))
            if r_:
                U[kk] = [x_ - r_ * y_ for x_, y_ in zip(U[kk], U[j])]; mu, d = gs()
        if d[kk] >= (0.75 - mu[kk][kk - 1] ** 2) * d[kk - 1]: kk += 1
        else: U[kk], U[kk - 1] = U[kk - 1], U[kk]; kk = max(kk - 1, 1)
    out = [lin(u_, B) for u_ in U]
    assert abs(idet(U)) == 1
    return out
def rest_UP(n):
    """rest of the chain's E8s in M_n when it has signature (3,1): split off U if a null vector of divisor 1 is found among the last links; return (det, Gram of the positive binary part reduced)."""
    c_ = chain[n]; Rb = c_['rest']; GR = gram(Rb)
    cand = [l for l in c_['links_last'] if all(q(l, e) == 0 for B in c_['E8s'] for e in B)]
    cand += [t_ for t_ in c_['ts'] if q(t_, t_) == 0]
    if c_['r'] == 9:
        Hl = perp(c_['final'][:8], c_['links_last']); cand += [lin(v, Hl) for v in null_lines(gram(Hl))]
    out = None
    for l in cand:
        if q(l, l) == 0 and divisor(l, Rb) == 1:
            partner = next((b for b in Rb if abs(q(l, b)) == 1), None)
            if partner is None:
                # combine basis vectors to reach product 1
                cs = [q(l, b) for b in Rb]; g_, co = 0, [0] * len(Rb)
                vec = (0,) * len(l); val = 0
                for b, cv in zip(Rb, cs):
                    if cv == 0: continue
                    if val == 0: vec, val = b, cv; continue
                    u_, v_, gg = (int(z) for z in sp.gcdex(val, cv))
                    vec = add(scal(u_, vec), scal(v_, b)); val = gg
                partner = vec
            Pb = perp([l, partner], Rb); GP = gram(Pb)
            out = (idet(GR), reduce2(GP) if len(Pb) == 2 else GP, True)
            break
    if out is None and len(Rb) == 4:
        Rb = maj_reduce(Rb); GR = gram(Rb)       # a shorter basis (floats choose the integer change of basis; everything after is exact)
        def nullcands():
            g44 = GR[3][3]
            for c3 in itertools.product(range(-45, 46), repeat=3):
                bb = sum(c3[i] * GR[i][3] for i in range(3)); cc = sum(c3[i] * c3[j] * GR[i][j] for i in range(3) for j in range(3))
                D = bb * bb - g44 * cc
                if D < 0: continue
                r = isqrt(D)
                if r * r != D: continue
                for sg in (1, -1):
                    if (-bb + sg * r) % g44 == 0: yield c3 + ((-bb + sg * r) // g44,)
        for cs in nullcands():
            l = lin(cs, Rb)
            if any(cs) and q(l, l) == 0 and divisor(l, Rb) == 1:
                vec = (0,) * len(l); val = 0
                for b in Rb:
                    cv = q(l, b)
                    if cv == 0: continue
                    if val == 0: vec, val = b, cv; continue
                    u_, v_, gg = (int(z) for z in sp.gcdex(val, cv))
                    vec = add(scal(u_, vec), scal(v_, b)); val = gg
                Pb = perp([l, vec], Rb)
                out = (idet(GR), reduce2(gram(Pb)), True); break
    return out if out else (idet(GR), None, False)
r20 = rest_UP(20); c20 = chain[20]
check('4c E20 = E8 + E8\' + R, R of signature (3,1), det -11: R = U + (positive binary form of det 11), not our U + A2 (det -3)', signature(gram(c20['rest'])) == (3, 1, 0) and r20[0] == -11 and r20[2] and idet(r20[1]) == 11, 'binary part (reduced) %s' % (r20[1],))
# E21
k = 13; links = [unit(j, k) for j in range(k)]
S21, t21 = simple_system(links); t0, g = prim(t21)
E8p = S21[:8]; lk2 = next_links(S21)                   # the four null links of the second E12
ours = links[:4]
cross = [[q(a, b) for b in ours] for a in lk2]
crossall = [[q(a, b) for b in links] for a in lk2]
M12p = lk2; allg = E8p + M12p + [t0]
rk_int = 4 + 4 - sp.Matrix([list(v) for v in M12p + ours]).rank()
check('4d E21 = E8 + E12\' + <4> exactly (index 1): t_0 = (-3,-3,1^11), <t_0,t_0> = 4; E12\' = E8\' + M\'_12 with four null links of products -1, Gram det -3 = our U + A2; det of the whole 1 x 1 x (-3) x 4 = -12 = 9 - 21',
      t0 == (-3, -3) + (1,) * 11 and q(t0, t0) == 4 and gram(lk2) == [[int(i == j) - 1 for j in range(4)] for i in range(4)] and idet(gram(allg)) == -12 and gram(S21) == cartanE(12),
      "the second space-time's links: %s" % (lk2,))
note("4d products of the second space-time's four links with our thirteen links (rows n'_1..n'_4)", crossall)
note("4d dimension of (span of n'_1..n'_4) cut (span of our first four links n_1..n_4); and cut the span of any four of our links (largest)", (rk_int,
     max(4 + 4 - sp.Matrix([list(v) for v in M12p + [links[i] for i in cmb]]).rank() for cmb in itertools.combinations(range(13), 4))))
Np = lin([1] * 4, lk2); N4 = lin([1] * 4, ours); N13 = lin([1] * 13, links)
note("4d time axes: <N',N'> (second space-time's observer), <N_4,N_4> (ours), <N',N_4>, cosh^2 between them; and against the sum of all thirteen links", (q(Np, Np), q(N4, N4), q(Np, N4), str(Fr(q(Np, N4) ** 2, q(Np, Np) * q(N4, N4))), str(Fr(q(Np, N13) ** 2, q(Np, Np) * q(N13, N13)))))
NS = tuple(int(2 <= i <= 5) for i in range(13))
note("4d N' in our links", Np)
check("4d the second space-time shares its three directions of space with the stage of OUR links 3, 4, 5, 6: n'_i - n'_j = -(n_(7-i) - n_(7-j)) (the twelve steps, one A3; the links enter with the opposite sign); its time axis is another one: cosh^2 between N' and n_3+n_4+n_5+n_6 below",
      all(add(lk2[i], lk2[j], -1) == add(links[5 - j], links[5 - i], -1) for i in range(4) for j in range(4)), str(Fr(q(Np, NS) ** 2, q(Np, Np) * q(NS, NS))))
# does our (3,1) lattice (first four links) lie in E12'?  and E8' against our four links
note("4d our four links against t_0 (<n_j, t_0>, zero would mean inside E12')", [q(l, t0) for l in ours])
# E25, E26, E30, E38
for n in (25, 26, 27, 29, 30, 33, 35, 36, 38):
    c_ = chain[n]; GR = gram(c_['rest'])
    note('4e E%d: chain %s; index %s; lines <t_0,t_0> = %s; rest of its %d E8s: rank %d, det %d, signature %s%s' % (n, ' > '.join(map(str, c_['storeys'])), c_['idx'],
         [q(t_, t_) for t_ in c_['ts']], 1 + len(c_['E8s']), len(c_['rest']), idet(GR), signature(GR), ('; Gram %s' % GR) if len(GR) <= 2 else ''), '')
c30 = chain[30]
check('4f E30 > E8 + E8\' + E8\'\' + (U + A2)\'\' + <4> + <28>, index 4 (and E12'' > E8'' + E3 + <-2>, index 2: 8 in all): three holons, ONE (3,1) lattice, two space-like lines (never two orthogonal space-times: the form has one negative direction)',
      c30['storeys'] == [30, 21, 12, 3] and c30['idx'] == 8 and [q(t_, t_) for t_ in c30['ts']] == [28, 4, -2] and signature(gram(c30['rest'])) == (5, 1, 0),
      'lines %s' % [q(t_, t_) for t_ in c30['ts']])

# ================================================================ 5. holons and what is between them
say('\n== 5. A holons and the rest between them (the chain\'s E8s)')
rows5 = []
for n in range(12, NMAX + 1):
    c_ = chain[n]; GR = gram(c_['rest']); sg = signature(GR)
    if sg[0] + sg[1] <= 4: rows5.append((n, 1 + len(c_['E8s']), len(GR), idet(GR), sg))
for r_ in rows5: say('     n = %2d: %d E8s (chain), rest rank %d det %d signature %s' % r_)
up = {}
for n in (12, 20, 28, 36):
    if signature(gram(chain[n]['rest'])) == (3, 1, 0): up[n] = rest_UP(n)
note('5a storeys n = 8A + 4 where the chain gives A holons and a (3,1) rest: (det, positive binary part after splitting U, U split found?)', up)
check('5a A holons joined by a (3,1) lattice at n = 8A + 4 = 12, 20, 28, 36 (A = 1..4): rest = U + [[2,1],[1,4A-2]], det 8A - 5 = 3, 11, 19, 27; A = 1 is U + A2 (six roots in the binary part), A >= 2 has one pair of roots there',
      all(n in up and up[n][2] and up[n][1] == [[2, 1], [1, (n - 8) // 2]] for n in (12, 20, 28, 36)), {n: v[1] for n, v in up.items()})

say('\nchecks: %d, failed: %d %s   (%.0f s)' % (sum(1 for v in RES.values() if isinstance(v, dict) and 'ok' in v), len(FAILS), FAILS, time.time() - T0))
json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
