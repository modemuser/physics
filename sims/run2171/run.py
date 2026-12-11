"""run2171: both sides extended.  A: the finite crystals of rank n - 1 inside the Lorentzian E_n (n = 9..24), their
clocks, and what the tick and the turn do to them.  B: the complement of E_k in E_n (k = 1..8, n <= 16), the (3,1)
complements below E12, Coxeter angles as rapidities, and one equation for angle and rapidity.  C: the dictionary and
a 'worth' for clusters kept apart on the links.
Exact integers / Fractions / sympy; floats only in LLL + short-vector search (every vector re-checked exactly) and
where digits are printed (lambda_n, rapidities).
Run: PYTHONPATH=. .venv/bin/python sims/run2171/run.py > sims/run2171/out.txt
"""
import sys, os, json, itertools, collections, time
from fractions import Fraction as Fr
from math import isqrt, gcd, sqrt, factorial
from functools import reduce
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
import numpy as np
import sympy as sp
import mpmath as mp
mp.mp.dps = 40
from physics import e8, tick, spacetime

C = collections.Counter
RES = {}; FAILS = []
T0 = time.time()
def check(key, cond, detail=''):
    print(('OK   ' if cond else 'FAIL ') + key + ((' | ' + str(detail)) if detail != '' else ''), flush=True)
    RES[key] = {'ok': bool(cond), 'detail': str(detail)}
    if not cond: FAILS.append(key)
def note(key, val):
    print('     ' + key + ' : ' + str(val), flush=True); RES[key] = {'note': str(val)}
def say(*a): print(*a, flush=True)

# ---------------------------------------------------------------- helpers (the lattice ones from run 2168)
def q(a, b): return sum(x * y for x, y in zip(a, b)) - sum(a) * sum(b)      # the links' form on Z^k
def add(a, b, c=1): return tuple(x + c * y for x, y in zip(a, b))
def irank(rows):
    A = [[Fr(x) for x in r] for r in rows]; r = 0
    if not A: return 0
    for c in range(len(A[0])):
        p = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if p is None: continue
        A[r], A[p] = A[p], A[r]
        for i in range(r + 1, len(A)):
            if A[i][c] != 0:
                f = A[i][c] / A[r][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        r += 1
        if r == len(A): break
    return r
PRIME = 2147483647
def prank(rows):
    """rank modulo the prime 2^31 - 1 (a lower bound of the rank, equal unless the prime divides a minor; entries are small)."""
    A = [[int(x) % PRIME for x in r] for r in rows]; r = 0
    if not A: return 0
    for c in range(len(A[0])):
        p = next((i for i in range(r, len(A)) if A[i][c]), None)
        if p is None: continue
        A[r], A[p] = A[p], A[r]; inv = pow(A[r][c], PRIME - 2, PRIME); pr = A[r]
        for i in range(r + 1, len(A)):
            if A[i][c]:
                f = A[i][c] * inv % PRIME; A[i] = [(x - f * y) % PRIME for x, y in zip(A[i], pr)]
        r += 1
        if r == len(A): break
    return r
def gram_q(vecs):
    V = np.array(vecs, dtype=np.int64); s_ = V.sum(axis=1); return V @ V.T - np.outer(s_, s_)
def rootsys(vecs, form, Cmat=None):
    n = len(vecs)
    if n == 0: return 'none', 0
    if Cmat is not None:
        V = np.array(vecs, dtype=np.int64); G = V @ Cmat @ V.T
    elif form is q: G = gram_q(vecs)
    else: G = np.array([[form(a, b) for b in vecs] for a in vecs])
    seen = set(); comps = []; tot = 0
    for i in range(n):
        if i in seen: continue
        st = [i]; comp = set()
        while st:
            x = st.pop()
            if x in comp: continue
            comp.add(x); st.extend(int(j) for j in np.nonzero(G[x])[0] if j != x and j not in comp)
        seen |= comp
        rk = prank([vecs[x] for x in sorted(comp)]); cnt = len(comp); cands = []; tot += rk
        if cnt == rk * (rk + 1): cands.append('A%d' % rk)
        if rk >= 4 and cnt == 2 * rk * (rk - 1): cands.append('D%d' % rk)
        if (rk, cnt) == (6, 72): cands = ['E6']
        if (rk, cnt) == (7, 126): cands = ['E7']
        if (rk, cnt) == (8, 240): cands = ['E8']
        comps.append(cands[0] if len(cands) == 1 else '?(rank %d, %d roots)' % (rk, cnt))
    key = lambda s: (s[0], int(s[1:]) if s[1:].isdigit() else 0)
    return ' + '.join(sorted(comps, key=key, reverse=True)), tot
def int_kernel(rows, n):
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
def hnf_rows(rows, n):
    A = [list(map(int, r)) for r in rows if any(r)]
    basis = []; c = 0
    while A and c < n:
        A = [r for r in A if any(r)]
        col = [r for r in A if r[c] != 0]
        if not col: c += 1; continue
        while len(col) > 1:
            col.sort(key=lambda r: abs(r[c])); p = col[0]
            for r in col[1:]:
                f = r[c] // p[c]
                for j in range(n): r[j] -= f * p[j]
            col = [r for r in col if r[c] != 0]
        p = col[0]; basis.append(tuple(p)); A = [r for r in A if r is not p and any(r)]; c += 1
    return basis
def inlat(v, Hb):
    v = list(v)
    for r in Hb:
        p = next(i for i, x in enumerate(r) if x)
        if v[p] % r[p]: return False
        f = v[p] // r[p]; v = [x - f * y for x, y in zip(v, r)]
    return not any(v)
def idet(M): return int(sp.Matrix(M).det()) if len(M) else 1
def lll_float(B, form):
    B = [tuple(b) for b in B]; n = len(B)
    def gs():
        G = [[float(form(a, b)) for b in B] for a in B]
        mu = [[0.0] * n for _ in range(n)]; d = [0.0] * n
        for i in range(n):
            for j in range(i):
                mu[i][j] = (G[i][j] - sum(mu[i][l] * mu[j][l] * d[l] for l in range(j))) / d[j]
            d[i] = G[i][i] - sum(mu[i][l] ** 2 * d[l] for l in range(i))
        return mu, d
    k = 1; mu, d = gs(); it = 0
    while k < n and it < 20000:
        it += 1
        ch = False
        for j in range(k - 1, -1, -1):
            r = round(mu[k][j])
            if r:
                B[k] = add(B[k], B[j], -r); ch = True
                for l in range(j): mu[k][l] -= r * mu[j][l]
                mu[k][j] -= r
        if d[k] >= (0.75 - mu[k][k - 1] ** 2) * d[k - 1]: k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]; mu, d = gs(); k = max(k - 1, 1)
    return B
def short_vectors(B, form, bound=2):
    """all x in span_Z(B), form(x,x) == bound (B a basis of a positive definite lattice). Fincke-Pohst after LLL."""
    if not B: return []
    B = lll_float(B, form); n = len(B); G = np.array([[form(a, b) for b in B] for a in B], dtype=float)
    L = np.linalg.cholesky(G)
    out = []; x = [0] * n
    def rec(i, rem):
        if i < 0:
            v = tuple(sum(x[j] * B[j][c] for j in range(n)) for c in range(len(B[0])))
            if form(v, v) == bound: out.append(v)
            return
        s = sum(x[j] * L[j][i] for j in range(i + 1, n)); r = sqrt(max(rem, 0.0)) + 1e-9
        lo = int(np.ceil((-r - s) / L[i][i])); hi = int(np.floor((r - s) / L[i][i]))
        for xi in range(lo, hi + 1):
            x[i] = xi; y = (xi * L[i][i] + s) ** 2
            if y <= rem + 1e-9: rec(i - 1, rem - y)
        x[i] = 0
    rec(n - 1, bound + 1e-9)
    return out
def signature(G):
    """(positive, negative, null) of a symmetric integer matrix, exact: Descartes' rule on the characteristic polynomial."""
    n = len(G)
    if n == 0: return (0, 0, 0)
    x = sp.symbols('x'); cf = sp.Matrix(G).charpoly(x).all_coeffs()      # leading first
    cf = [int(c) for c in cf]
    nul = 0
    while cf and cf[-1] == 0: cf.pop(); nul += 1
    nz = [c for c in cf if c != 0]
    pos = sum(1 for a, b in zip(nz, nz[1:]) if a * b < 0)
    return (pos, n - nul - pos, nul)

# ---------------------------------------------------------------- E_n in simple-root coordinates
STD = list(tick.STANDARD_ORDER)                     # 0 = the ninth reflection (node 9 of E_n, the affine node)
def cart(n): return np.array(spacetime.cartan(n), dtype=np.int64)
def refl_mats(n):
    Cn = cart(n); I = np.eye(n, dtype=np.int64)
    return {i: I - np.outer(I[i - 1], Cn[i - 1]) for i in range(1, n + 1)}
def word(n, order, S=None):
    S = S or refl_mats(n); M = np.eye(n, dtype=np.int64)
    for k in order: M = S[k] @ M
    return M
def tick_n(n, S=None):                               # the nine reflections of E9 inside E_n (n >= 9), standard order
    return word(n, [9 if i == 0 else i for i in STD], S)
def turn_n(n, S=None):                               # all n reflections: the tick's order, then s_10..s_n (n >= 9); for n <= 8 the storey's own
    if n >= 9: return word(n, [9 if i == 0 else i for i in STD] + list(range(10, n + 1)), S)
    return word(n, [i for i in STD if 1 <= i <= n], S)
def closure(n, nodes):
    """the roots generated by the simple roots at `nodes` (a finite parabolic), as tuples in E_n coordinates."""
    Cn = spacetime.cartan(n)
    nb = {i: [j for j in range(n) if j != i - 1 and Cn[i - 1][j]] for i in nodes}
    start = [tuple(int(a == i - 1) for a in range(n)) for i in nodes]
    seen = set(start); st = list(start)
    while st:
        v = st.pop()
        for i in nodes:
            p = 2 * v[i - 1] - sum(v[j] for j in nb[i])
            if p:
                w = list(v); w[i - 1] -= p; w = tuple(w)
                if w not in seen:
                    seen.add(w); st.append(w)
                    if len(seen) > 5000: return None
    return sorted(seen)
def formn(Cn):
    return lambda a, b: int(np.asarray(a) @ Cn @ np.asarray(b))

# ================================================================ A. discreteness up
say('== A. the finite crystals of rank n - 1 inside E_n, n = 9..24 (real roots: one per node j = 1..9 left out)')
TABLE_A = {}
NAMES = {1: 'D%d', 2: 'A%d'}
def expected_type(n, j):
    def A(m): return ['A%d' % m] if m >= 1 else []
    parts = {1: ['D%d' % (n - 1)] if n - 1 >= 4 else ['A3'], 2: A(n - 1), 3: A(n - 2) + ['A1'], 4: A(n - 4) + ['A2', 'A1'],
             5: A(n - 5) + ['A4'], 6: ['D5'] + A(n - 6), 7: ['E6'] + A(n - 7), 8: ['E7'] + A(n - 8), 9: ['E8'] + A(n - 9)}[j]
    key = lambda s: (s[0], int(s[1:]))
    return ' + '.join(sorted(parts, key=key, reverse=True))
detR = {1: lambda n: 4, 2: lambda n: n, 3: lambda n: 2 * (n - 1), 4: lambda n: 6 * (n - 3), 5: lambda n: 5 * (n - 4),
        6: lambda n: 4 * (n - 5), 7: lambda n: 3 * (n - 6), 8: lambda n: 2 * (n - 7), 9: lambda n: (n - 8)}
okA1 = okA2 = okFix = okRho = True
nearest = {}; tickfix = {}; kept_any = []
for n in range(9, 25):
    Cn = cart(n); f = formn(Cn); S = refl_mats(n); W = tick_n(n, S); Tn = turn_n(n, S)
    assert (W.T @ Cn @ W == Cn).all() and (Tn.T @ Cn @ Tn == Cn).all()
    rows = []
    if n >= 10:
        Ci = sp.Matrix(Cn.tolist()).inv()
        rho = [sum(Ci[i, j] for j in range(n)) for i in range(n)]; rho2 = sum(rho)
        okRho &= rho2 < 0
    for j in range(1, 10):
        nodes = [i for i in range(1, n + 1) if i != j]
        if n == 9 and j == 9: nodes = list(range(1, 9))
        R = closure(n, nodes); typ, rk = rootsys(R, f, Cn)
        okA1 &= (typ == expected_type(n, j) and rk == n - 1)
        Rs = set(R); Ra = np.array(R, dtype=np.int64)
        WR = Ra @ W.T; TR = Ra @ Tn.T
        keptW = sum(1 for v in WR if tuple(int(x) for x in v) in Rs)
        fixW = int((WR == Ra).all(axis=1).sum())
        keptT = sum(1 for v in TR if tuple(int(x) for x in v) in Rs)
        if n >= 10:
            w = [Ci[i, j - 1] for i in range(n)]; w2 = Ci[j - 1, j - 1]
            den = reduce(lambda a, b: a * b // gcd(a, b), [sp.Rational(x).q for x in w], 1)
            ui = [int(x * den) for x in w]; g = reduce(gcd, [abs(x) for x in ui]); ui = [x // g for x in ui]
            u2 = f(ui, ui); gj = abs(int(np.asarray(ui) @ Cn[:, j - 1]))
            ix2 = Fr(detR[j](n) * u2, 9 - n); ix = isqrt(int(ix2)) if ix2.denominator == 1 and isqrt(int(ix2)) ** 2 == ix2 else -1
            okA2 &= (w2 == sp.Rational(detR[j](n), 9 - n) and w2 < 0 and all(f(ui, r) == 0 for r in R[:50]))
            ua = np.array(ui, dtype=np.int64)
            lineW = bool((W @ ua == ua).all() or (W @ ua == -ua).all()); lineT = bool((Tn @ ua == ua).all() or (Tn @ ua == -ua).all())
            if lineW or lineT: kept_any.append((n, j))
            ch2 = sp.Rational(rho[j - 1] ** 2, rho2 * w2)
            rows.append(dict(j=j, type=typ, roots=len(R), w2=str(w2), u2=u2, gcd=gj, index=ix, keptW=keptW, fixW=fixW, keptT=keptT, cosh2rho=ch2))
        else:
            rows.append(dict(j=j, type=typ, roots=len(R), w2='none', u2=None, index=None, keptW=keptW, fixW=fixW, keptT=keptT, cosh2rho=None))
        if j == 9: tickfix[n] = (keptW, fixW, keptT, len(R))
    TABLE_A[n] = rows
    if n >= 10:
        nearest[n] = (min(rows, key=lambda r: r['cosh2rho'])['j'], str(rho2))
    # the fixed spaces
    Wm = sp.Matrix(W.tolist()); Tm = sp.Matrix(Tn.tolist())
    fx = (Wm - sp.eye(n)).nullspace()
    if fx:
        Bf = [list(v.T) for v in fx]
        den = [reduce(lambda a, b: a * b // gcd(a, b), [sp.Rational(x).q for x in v], 1) for v in Bf]
        Bf = [[int(x * d) for x in v] for v, d in zip(Bf, den)]
        sg = signature([[f(a, b) for b in Bf] for a in Bf])
    else: sg = (0, 0, 0)
    okFix &= (len(fx) == max(n - 9, 1) and sg == (n - 10 if n >= 10 else 0, 0, 1) and len((Tm - sp.eye(n)).nullspace()) == (1 if n == 9 else 0))
    mfx = (Tm + sp.eye(n)).nullspace()
    if n in (9, 10, 11, 12, 17, 24): print('     fixed spaces n=%d' % n, len(fx), sg, len((Tm - sp.eye(n)).nullspace()), len(mfx), flush=True)
    RES['A fixed n=%d' % n] = {'note': 'tick fixed space dim %d signature (+,-,0) = %s; turn: fixed dim %d, (-1)-space dim %d' % (len(fx), sg, len((Tm - sp.eye(n)).nullspace()), len(mfx))}
check('A1 for every n = 9..24 and every node j = 1..9 left out the real roots are a finite system of rank n - 1 of type D_(n-1), A_(n-1), A_(n-2) + A1, A_(n-4) + A2 + A1, A_(n-5) + A4, D5 + A_(n-6), E6 + A_(n-7), E7 + A_(n-8), E8 + A_(n-9) (j = 1..9)', okA1)
check('A1 the clock of crystal j (n >= 10) is the line of the j-th weight w_j, orthogonal to the crystal, with <w_j, w_j> = det(R_j)/(9 - n) < 0: 4, n, 2(n-1), 6(n-3), 5(n-4), 4(n-5), 3(n-6), 2(n-7), n-8 over 9 - n', okA2)
check('A2 the tick W (nine reflections) fixes exactly the complement of nodes 1..9: dimension n - 9 (delta and the simple roots 11..n), signature (n - 10, 0) + one null line (n = 9: delta alone): NO time-like vector is fixed; the turn c_n fixes no vector at all (n >= 10; at n = 9 it is the tick and fixes delta)', okFix)
check('A2 neither the tick nor the turn keeps the clock line of any of the nine crystals (w_j -> +-w_j never), n = 10..24', not kept_any, kept_any)
check('A3 the Weyl vector rho (all <rho, alpha_i> = 1) is time-like for n = 10..24: it lies inside the chamber, orthogonal to no real root (its crystal is empty)', okRho)
say('\n  TABLE A (real roots).  per n: node j left out: type | <w_j,w_j> | primitive clock vector u_j: <u,u>, index of (R_j + Z u_j) in E_n | roots kept by one tick / fixed pointwise by the tick / kept by one turn c_n (of all roots)')
for n in range(9, 25):
    say('  n = %d' % n + ('   [semidefinite: no time-like line; each crystal is orthogonal to the null delta]' if n == 9 else '   nearest the Weyl vector: node %d (<rho,rho> = %s)' % nearest[n]))
    for r in TABLE_A[n]:
        if n == 9:
            say('     j=%d  %-18s  tick keeps %d, fixes %d, turn keeps %d of %d' % (r['j'], r['type'], r['keptW'], r['fixW'], r['keptT'], r['roots']))
        else:
            say('     j=%d  %-18s  <w,w> = %-8s  <u,u> = %-6d index %-3d  tick keeps %d, fixes %d, turn keeps %d of %d;  cosh^2(to rho) = %s = %.4f'
                % (r['j'], r['type'], r['w2'], r['u2'], r['index'], r['keptW'], r['fixW'], r['keptT'], r['roots'], r['cosh2rho'], float(r['cosh2rho'])))
note('A3 node whose clock is nearest the Weyl vector, by n', {n: nearest[n][0] for n in nearest})
note('A2 node-9 crystal E8 + A_(n-9): (roots kept by one tick, fixed pointwise by the tick, kept by one turn, all roots) by n', tickfix)
check('A2 the tick fixes pointwise exactly the steps among links 2..k of the node-9 crystal, an A_(n-10): (n-9)(n-10) roots, and no root of E8',
      all(tickfix[n][1] == (n - 9) * (n - 10) for n in range(9, 25)), {n: tickfix[n][1] for n in (9, 10, 12, 16, 17)})

# E12: space as a crystal
n = 9; Cn = cart(9); W9 = tick_n(9); R8 = closure(9, list(range(1, 9))); R8s = set(R8)
kept8 = [r for r in R8 if tuple(int(x) for x in W9 @ np.array(r)) in R8s]
check('A2 the 126 roots of E8 that one tick sends to roots of E8 again (no delta added) are an E7', rootsys(kept8, None, Cn)[0] == 'E7', rootsys(kept8, None, Cn)[0])
n = 12; Cn = cart(n); f = formn(Cn); Lk = spacetime.null_links(n); W = tick_n(n); Tn = turn_n(n)
steps = [tuple(a - b for a, b in zip(Lk[i], Lk[j])) for i in range(4) for j in range(4) if i != j]
R9 = set(closure(n, [i for i in range(1, 13) if i != 9]))
A3part = [r for r in R9 if not any(r[:8])]
fixed_steps = [s for s in steps if tuple(int(x) for x in W @ np.array(s)) == s]
kept_steps = [s for s in steps if tuple(int(x) for x in W @ np.array(s)) in set(steps)]
turn_kept = [s for s in steps if tuple(int(x) for x in Tn @ np.array(s)) in set(steps)]
tl = [tuple(int(x) for x in Tn @ np.array(l)) for l in Lk]
check("A5 at E12 the node-9 crystal is E8 + A3 = N-perp and its A3 is exactly the twelve steps n_i - n_j of space; the tick fixes the six steps among links 2, 3, 4 and moves the six through link 1 out of the crystal",
      set(A3part) == set(steps) and len(fixed_steps) == 6 and len(kept_steps) == 6 and all(s in [tuple(a - b for a, b in zip(Lk[i], Lk[j])) for i in (1, 2, 3) for j in (1, 2, 3) if i != j] for s in fixed_steps))
note('A5 one turn c_12 keeps this many of the twelve steps as steps (I expected 0 when writing the check)', len(turn_kept))
note('A5 the turn c_12 on the four links: c n_j - n_(j-1 cyclic) in simple-root coordinates', [tuple(a - b for a, b in zip(tl[j], Lk[(j - 1) % 4])) for j in range(4)])
ws = [tuple(int(x) for x in W @ np.array(l)) for l in Lk]
th12 = tuple(list(e8.THETA) + [0, 0, 0, 0])
check('A5 the tick adds n_1 + theta to every link but the first: W n_1 = n_1, W n_j = n_j + n_1 + theta (j >= 2), theta the highest root of E8',
      all(ws[j] == tuple(a + b + c for a, b, c in zip(Lk[j], Lk[0], th12)) for j in (1, 2, 3)))
dl = tuple(-x for x in Lk[0])
note('A5 the tick on the four links of E12, W n_j - n_j in (E8 part, links part)', [(tuple(a - b for a, b in zip(w, l))[:8], tuple(a - b for a, b in zip(w, l))[8:]) for w, l in zip(ws, Lk)])
check('A5 the tick fixes link 1 (= -delta) and sends links 2, 3, 4 to n_j + (one common vector d): W n_j - n_j is the same for j = 2, 3, 4, so it keeps their differences',
      ws[0] == Lk[0] and len({tuple(a - b for a, b in zip(w, l)) for w, l in zip(ws[1:], Lk[1:])}) == 1)

# ---------------------------------------------------------------- A4. lattice roots that are not real: time axes inside M_n
say('\n== A4. norm-2 vectors of M_n orthogonal to a time axis v in M_n (weights w_i = -<n_i, v>/g > 0; a orthogonal to v iff sum a_i w_i = 0)')
def multisets(k, vals):
    return itertools.combinations_with_replacement(vals, k)
EXTRA = {}
tA4 = time.time()
for n in range(10, 25):
    k = n - 8; found = {}
    vals = range(1, 7) if k <= 10 else range(1, 6)
    ntest = 0
    byw = {}
    for w in multisets(k, vals):
        if reduce(gcd, w) != 1: continue
        sw = sum(w); s2 = sum(x * x for x in w)
        if not sw * sw > (k - 1) * s2: continue              # v time-like
        ntest += 1
        v = tuple(sw - (k - 1) * x for x in w); g = reduce(gcd, [abs(x) for x in v]); v = tuple(x // g for x in v)
        ev = [q(v, tuple(int(i == j) for j in range(k))) for i in range(k)]
        assert q(v, v) < 0 and all(ev[i] * w[0] == ev[0] * w[i] for i in range(k))
        B = int_kernel([list(w)], k)
        rts = short_vectors(B, q, 2)
        assert all(q(r, v) == 0 and q(r, r) == 2 for r in rts)
        typ, rk = rootsys(rts, q) if rts else ('none', 0)
        if rk == k - 1:
            byw[w] = typ
            Hb = hnf_rows(rts, k); dR = idet([[q(a, b) for b in Hb] for a in Hb])
            gv = reduce(gcd, [abs(q(v, tuple(int(i == j) for j in range(k)))) for i in range(k)])
            dperp = Fr(-q(v, v) * (k - 1), gv * gv)
            key = typ
            if key not in found or -q(v, v) < found[key][1]:
                found[key] = (w, -q(v, v), v, dR, str(dperp), len(rts))
    EXTRA[n] = (ntest, found, byw)
    say('  n = %d (k = %d links; weights 1..%d; %d time axes tried): crystals E8 + R, R of rank k - 1 = %d:' % (n, k, max(vals), ntest, k - 1))
    for typ, (w, v2, v, dR, dperp, nr) in sorted(found.items(), key=lambda kv: -kv[1][5]):
        say('       R = %-22s (%4d roots)  weights %s  primitive v: <v,v> = -%d, det(root lattice) = %d, det(v-perp in M_n) = %s' % (typ, nr, C(w).most_common() if k > 6 else w, v2, dR, dperp))
note('A4 seconds', round(time.time() - tA4, 1))
check('A4 every n: the axis N (weights all 1) gives R = A_(n-9), the steps (CRY-1902)', all(EXTRA[n][2].get((1,) * (n - 8)) == 'A%d' % (n - 9) for n in range(10, 25)))
check('A4 CRY-1902 reproduced: weights (2,2,1^(k-2)) give A2 + A1, A4, D5, E6, E7, E8 at n = 12..17',
      [EXTRA[n][2].get((1,) * (n - 10) + (2, 2)) for n in range(12, 18)] == ['A2 + A1', 'A4', 'D5', 'E6', 'E7', 'E8'],
      [EXTRA[n][2].get((1,) * (n - 10) + (2, 2)) for n in range(12, 18)])
check('A4 at E10 the only crystal found inside M_10 is A1 (the step); E10 has no norm-2 vector that is not a real root (textbook, from memory: its Weyl group is the full reflection group)', set(EXTRA[10][1]) == {'A1'}, set(EXTRA[10][1]))
real9 = lambda n: 'A%d' % (n - 9)
note('A4 types R found beyond the steps, by n (each E8 + R is a definite crystal of rank n - 1 made of lattice roots, not all real)', {n: sorted(t for t in EXTRA[n][1] if t != real9(n)) for n in EXTRA})

# ================================================================ B. continuity down
say('\n== B. the complement of E_k (nodes 1..k) in E_n: rank, signature (+,-,0), determinant; 1 <= k <= 8, k < n <= 16')
Qtype = {}
C8 = cart(8); f8 = formn(C8)
for k in range(1, 8):
    Bk = int_kernel([list(C8[i]) for i in range(k)], 8)
    rts = short_vectors(Bk, f8, 2); typ, rk = rootsys(rts, f8)
    Hb = hnf_rows(rts, 8); same = all(inlat(b, Hb) for b in Bk)
    Qtype[k] = (typ, idet([[f8(a, b) for b in Bk] for a in Bk]), same, Bk)
Qtype[8] = ('0', 1, True, [])
check('B1 Q_k = the complement of E_k in E8 is the root lattice E7, D6, A5, A4, A3, A2, A1 (k = 1..7), determinant 2, 4, 6, 5, 4, 3, 2',
      [Qtype[k][0] for k in range(1, 8)] == ['E7', 'D6', 'A5', 'A4', 'A3', 'A2', 'A1'] and [Qtype[k][1] for k in range(1, 8)] == [2, 4, 6, 5, 4, 3, 2] and all(Qtype[k][2] for k in range(1, 8)),
      [(k, Qtype[k][0], Qtype[k][1]) for k in range(1, 8)])
TABLE_B = {}; okB = True
for k in range(1, 9):
    for n in range(k + 1, 17):
        Cn = cart(n); f = formn(Cn)
        Bk = int_kernel([list(Cn[i]) for i in range(k)], n)
        G = [[f(a, b) for b in Bk] for a in Bk]; sg = signature(G); d = idet(G)
        TABLE_B[(k, n)] = (len(Bk), sg, d)
        if n >= 9:
            Lk = spacetime.null_links(n)
            gens = [tuple(list(b) + [0] * (n - 8)) for b in Qtype[k][3]] + Lk
            H1 = hnf_rows(gens, n); H2 = hnf_rows(Bk, n)
            okB &= all(inlat(b, H1) for b in Bk) and all(inlat(b, H2) for b in gens) and d == Qtype[k][1] * (9 - n)
            okB &= sg == ((n - k - 1, 1, 0) if n >= 10 else (8 - k, 0, 1))
        else:
            okB &= sg == (n - k, 0, 0)
check('B1 for n >= 9 the complement of E_k in E_n is Q_k + M_n exactly (same lattice), determinant det(Q_k)(9 - n), signature (n - k - 1, 1) for n >= 10 and (8 - k, 0) with one null direction at n = 9; for n <= 8 it is positive definite of rank n - k', okB)
say('  TABLE B: signature (+,-) [* = one null direction], determinant below it')
say('   k\\n ' + ''.join('%9d' % n for n in range(2, 17)))
for k in range(1, 9):
    say('   %d   ' % k + ''.join(('%9s' % ('(%d,%d)%s' % (TABLE_B[(k, n)][1][0], TABLE_B[(k, n)][1][1], '*' if TABLE_B[(k, n)][1][2] else '')) if (k, n) in TABLE_B else '%9s' % '') for n in range(2, 17)))
    say('    det' + ''.join(('%9d' % TABLE_B[(k, n)][2] if (k, n) in TABLE_B else '%9s' % '') for n in range(2, 17)))
note('B1 the (3,1) complements: (k, n) with signature (3,1,0)', [kn for kn, v in TABLE_B.items() if v[1] == (3, 1, 0)])
note('B1 (3,0) + null', [kn for kn, v in TABLE_B.items() if v[1] == (3, 0, 1)])
# definite complements below 9: root systems
low = {}
for k in range(1, 8):
    for n in range(k + 1, 9):
        Cn = cart(n); f = formn(Cn); Bk = int_kernel([list(Cn[i]) for i in range(k)], n)
        rts = short_vectors(Bk, f, 2); low[(k, n)] = (rootsys(rts, f)[0] if rts else 'no roots', TABLE_B[(k, n)][2])
note('B1 definite complements for n <= 8: (k, n): (roots of the complement, determinant)', low)

# the (3,1) complements below E12
def null_link_sets(k, n, box=2):
    """sets of four null vectors with mutual product -1 in the complement of E_k in E_n; search: (vector of Q_k of norm <= 6) + (links, coefficients in the box)."""
    Cn = cart(n); f = formn(Cn); Lk = spacetime.null_links(n); m = n - 8
    Qb = [tuple(list(b) + [0] * (n - 8)) for b in Qtype[k][3]]
    qv = [tuple([0] * n)]
    for nm in (2, 4, 6): qv += short_vectors(Qb, f, nm)
    nulls = []
    for cf in itertools.product(range(-box, box + 1), repeat=m):
        lv = tuple(sum(c * l[i] for c, l in zip(cf, Lk)) for i in range(n)); ln = f(lv, lv)
        for y in qv:
            if f(y, y) + ln == 0 and (any(y) or any(cf)):
                nulls.append(tuple(a + b for a, b in zip(y, lv)))
    nulls = sorted(set(nulls)); idx = {v: i for i, v in enumerate(nulls)}
    Gm = np.array([[f(a, b) for b in nulls] for a in nulls])
    adj = [set(int(j) for j in np.nonzero(Gm[i] == -1)[0]) for i in range(len(nulls))]
    quads = []
    for i in range(len(nulls)):
        for j in adj[i]:
            if j <= i: continue
            cij = adj[i] & adj[j]
            for a in cij:
                if a <= j: continue
                for b in cij & adj[a]:
                    if b > a: quads.append((i, j, a, b))
    return nulls, quads, f, Lk
nulls, quads, f10, Lk10 = null_link_sets(6, 10)
check('B2 the complement of E6 in E10 (= A2 + U, determinant -3) holds sets of four null links with Gram 1 - J: it is isometric to M_12 = the complement of E8 in E12',
      len(quads) > 0 and TABLE_B[(6, 10)][2] == -3, '%d null vectors in the box, %d sets of four' % (len(nulls), len(quads)))
A2r = [tuple(list(r) + [0, 0]) for r in short_vectors(Qtype[6][3], f8, 2)]
xy = next((x, y) for x in A2r for y in A2r if f10(x, y) == 1)
n1, n2 = Lk10; ex = [n1, n2, tuple(a + b + c for a, b, c in zip(n1, n2, xy[0])), tuple(a + b + c for a, b, c in zip(n1, n2, xy[1]))]
exsteps = [tuple(a - b for a, b in zip(ex[i], ex[j])) for i in range(4) for j in range(4) if i != j]
Nex = tuple(sum(v[i] for v in ex) for i in range(10))
W10 = tick_n(10); T10 = turn_n(10)
wex = [tuple(int(x) for x in W10 @ np.array(l)) for l in ex]
H6 = hnf_rows(int_kernel([list(cart(10)[i]) for i in range(6)], 10), 10)
check('B2 explicit: n_1, n_2, n_1 + n_2 + x, n_1 + n_2 + y (x, y roots of the A2 with <x,y> = 1): Gram 1 - J, a basis (determinant -3), twelve steps of norm 2, sum N with <N,N> = -12',
      [[f10(a, b) for b in ex] for a in ex] == [[0 if i == j else -1 for j in range(4)] for i in range(4)] and all(f10(s, s) == 2 for s in exsteps) and f10(Nex, Nex) == -12
      and all(inlat(b, hnf_rows(ex, 10)) for b in int_kernel([list(cart(10)[i]) for i in range(6)], 10)), (xy[0][:8], xy[1][:8]))
fixl = sum(1 for a, b in zip(wex, ex) if a == b); inl = sum(1 for a in wex if inlat(a, H6))
fixs = sum(1 for s in exsteps if tuple(int(x) for x in W10 @ np.array(s)) == s)
ins = sum(1 for s in exsteps if inlat(tuple(int(x) for x in W10 @ np.array(s)), H6))
tin = sum(1 for a in ex if inlat(tuple(int(x) for x in T10 @ np.array(a)), H6))
check('B3 the tick on that space-time inside E10: fixes one link (n_1 = -delta) and no step; it does not keep the lattice (images of links / steps still in the complement of E6 counted in the detail)',
      fixl == 1 and fixs == 0 and inl < 4, 'links fixed %d, links whose image stays in E6-perp %d of 4; steps fixed %d, staying %d of 12; turn c_10: links staying %d of 4' % (fixl, inl, fixs, ins, tin))
nulls7, quads7, f11, Lk11 = null_link_sets(7, 11)
check('B2 the complement of E7 in E11 (= A1 + M_11, signature (3,1), determinant -4) holds NO four null links with Gram 1 - J (search in the box; by hand: index^2 = 3/4 is impossible)',
      len(quads7) == 0 and TABLE_B[(7, 11)][2] == -4, '%d null vectors in the box' % len(nulls7))
G711 = np.array([[f11(a, b) for b in nulls7] for a in nulls7])
tri7 = sum(1 for i in range(len(nulls7)) for j in range(i + 1, len(nulls7)) if G711[i, j] == -1 for a in range(j + 1, len(nulls7)) if G711[i, a] == -1 and G711[j, a] == -1)
note('B2 in E7-perp of E11: sets of three null vectors with mutual product -1 in the box (the three links of M_11 are one)', tri7)
check('B2 in E10 the complement of E_k has the determinant of M_(18-k) for k = 3..8 (-(9-k)) and not for k = 1, 2 (-2, -4 against -8, -7); for k = 3..7 it is Q_k + U with Q_k = A_(8-k), which is M_(18-k) = U + A_(8-k)',
      all(TABLE_B[(k, 10)][2] == -(9 - k) for k in range(3, 9)) and TABLE_B[(1, 10)][2] == -2 and TABLE_B[(2, 10)][2] == -4)
# (5,9): A3 + null
A3r = short_vectors(Qtype[5][3], f8, 2)
Wlin = np.array(tick.tick_matrix(), dtype=np.int64)
A3s = set(A3r)
k1 = sum(1 for r in A3r if tuple(int(x) for x in Wlin @ np.array(r)) in A3s)
k2 = sum(1 for r in A3r if tuple(int(x) for x in Wlin @ Wlin @ np.array(r)) in A3s)
note("B1 (5,9): the complement of E5 = D5 in E9 is A3 + Z delta: twelve roots ('steps') and one null line; its roots kept modulo delta by one tick, by two ticks (of 12)", (len(A3r), k1, k2))

# ---------------------------------------------------------------- B4/B5: angles and rapidities
say('\n== B4/B5. Coxeter angles, the modem map sin(theta) = tanh(phi), and one equation through n = 9')
x = sp.symbols('x')
def cox_formula(n): return sp.cancel((x ** (n - 2) * (x ** 3 - x - 1) + x ** 3 + x ** 2 - 1) / (x - 1))
okF = True
for n in range(4, 17):
    cp = sp.Matrix(turn_n(n).tolist()).charpoly(x).as_expr()
    okF &= sp.expand(cp - cox_formula(n)) == 0
check('B5 the Coxeter polynomial of E_n is [x^(n-2)(x^3 - x - 1) + x^3 + x^2 - 1]/(x - 1) for n = 4..16 (characteristic polynomial of the product of the n reflections; textbook form, here checked)', okF)
hcox = {4: 5, 5: 8, 6: 12, 7: 18, 8: 30}
expo = {}
okE = True
for n, h in hcox.items():
    P = sp.Poly(cox_formula(n), x); cf = [int(c_) for c_ in P.all_coeffs()]
    ms = [m for m in range(1, h) if abs(mp.polyval(cf, mp.exp(2j * mp.pi * mp.mpf(m) / h))) < 1e-12]
    expo[n] = ms; okE &= (len(ms) == n) and sp.rem(P.as_expr(), sp.cyclotomic_poly(h, x), x) == 0
check('B4 exponents (angles 2 pi m/h) of E4..E8: h = 5, 8, 12, 18, 30', okE, expo)
def lam(n):
    g = lambda z_: (z_ ** (n - 2) * (z_ ** 3 - z_ - 1) + z_ ** 3 + z_ ** 2 - 1) / (z_ - 1)
    a, b = mp.mpf('1.0001'), mp.mpf(2)
    assert g(a) < 0 < g(b)
    for _ in range(60):
        m_ = (a + b) / 2
        if g(m_) < 0: a = m_
        else: b = m_
    return mp.findroot(g, (a + b) / 2)
LAM = {n: lam(n) for n in range(10, 25)}
ETA = {n: mp.log(LAM[n]) for n in LAM}
def Sid(n, z, fn): return fn((n + 1) * z / 2) - fn((n - 3) * z / 2) - fn((n - 5) * z / 2)
okS = all(abs(Sid(n, 2 * mp.pi * m / hcox[n], mp.sin)) < mp.mpf(10) ** -35 for n in hcox for m in expo[n]) and all(abs(Sid(n, ETA[n], mp.sinh)) < mp.mpf(10) ** -30 for n in ETA)
check('B5 ONE equation: S((n+1)z/2) = S((n-3)z/2) + S((n-5)z/2) holds with S = sin, z = 2 pi m/h for every exponent of E4..E8, and with S = sinh, z = ln(lambda_n) for n = 10..24 (40 digits; by hand it is the Coxeter polynomial divided by x^((n+1)/2), exact)', okS)
z = sp.symbols('z')
Fz = sp.series(sp.log((sp.exp(-3 * z) - sp.exp(-z) - 1) / (sp.exp(3 * z) - sp.exp(z) - 1)) / z, z, 0, 7).removeO()
nser = sp.expand(5 + Fz)
check('B5 as one analytic function: n = 5 + (1/z) ln[(e^(-3z) - e^(-z) - 1)/(e^(3z) - e^z - 1)] is even in z, and n = 9 + 30 z^2 + ... : z^2 = eta^2 > 0 above nine, z^2 = -theta^2 < 0 below',
      nser.coeff(z, 0) == 9 and nser.coeff(z, 2) == 30 and nser.coeff(z, 1) == 0 and nser.coeff(z, 3) == 0, str(nser))
def n_of(zc): return 5 + mp.log((mp.exp(-3 * zc) - mp.exp(-zc) - 1) / (mp.exp(3 * zc) - mp.exp(zc) - 1)) / zc
vals = {n: n_of(mp.mpc(0, 2 * mp.pi / hcox[n])) for n in hcox}
check('B5 the function returns n = 4, 5, 6, 7, 8 at z = 2 pi i/h (h = 5, 8, 12, 18, 30) and n = 10..24 at z = ln lambda_n (30 digits)',
      all(abs(vals[n] - n) < mp.mpf(10) ** -30 for n in hcox) and all(abs(n_of(ETA[n]) - n) < mp.mpf(10) ** -28 for n in ETA))
say('     z^2 by storey (negative: an angle; positive: a rapidity), against (n - 9)/30:')
for n in range(4, 25):
    if n == 9: say('       n = 9   z^2 = 0 (double root at 1: the shear)'); continue
    z2 = -(2 * mp.pi / hcox[n]) ** 2 if n < 9 else ETA[n] ** 2
    say('       n = %-2d  z^2 = %+.10f   (n-9)/30 = %+.6f   %s' % (n, float(z2), (n - 9) / 30, ('theta = 2 pi/%d' % hcox[n]) if n < 9 else ('lambda_n = %.10f, eta = %.10f' % (float(LAM[n]), float(ETA[n])))))
c9 = sp.Poly(sp.cancel(cox_formula(9) / (x - 1) ** 2), x)
check('B5 the slope 30 is the product of the three periods: the Coxeter polynomial of E9 is (x - 1)^2 Phi_2 Phi_3 Phi_5 and Phi_2 Phi_3 Phi_5 at x = 1 is 2 x 3 x 5 = 30 (also E8\'s Coxeter number)',
      sp.expand(c9.as_expr() - (x + 1) * (x ** 2 + x + 1) * (x ** 4 + x ** 3 + x ** 2 + x + 1)) == 0 and c9.eval(1) == 30)
say('     R_n = product of (1 - x) over the roots that stay on the circle = (9 - n)/(4 sin^2(theta/2)) below nine, (n - 9)/(4 sinh^2(eta/2)) above; R_9 = 30:')
say('       ' + ', '.join('n=%d: %.6f' % (n, float((9 - n) / (4 * mp.sin(mp.pi / hcox[n]) ** 2)) if n < 9 else float((n - 9) / (4 * mp.sinh(ETA[n] / 2) ** 2))) for n in (4, 5, 6, 7, 8, 10, 11, 12, 13, 16, 17, 24)))
# the determinant identity
okD = True
for n in list(hcox) + [10, 12, 16, 17]:
    P = sp.Poly(cox_formula(n), x); r = P.nroots(n=30, maxsteps=300)
    prod = mp.mpf(1)
    for zc in r: prod *= (1 - mp.mpc(complex(zc)))
    okD &= abs(prod.real - (9 - n)) < 1e-9
check('B5 the determinant: product over all roots of (1 - x) = 9 - n; the leaving pair contributes 4 sin^2(theta/2) below nine and -4 sinh^2(eta/2) above (digits)', okD)
# the modem map on Coxeter angles
say('     Coxeter angles as rapidities, u = sin(2 pi m/h) = tanh(phi), N = (1 - u)/(1 + u) = exp(-2 phi):')
US = {}
for n in (6, 7, 8):
    h = hcox[n]
    for m in expo[n]:
        u = sp.sin(2 * sp.pi * sp.Rational(m, h)); uf = float(u)
        if uf <= 1e-12: continue
        US[(n, m)] = uf
        mpu = sp.minimal_polynomial(u, x)
        say('       E%d m = %-2d  theta = %7.3f deg  u = %.10f  phi = %.10f  N = %.10f   minimal polynomial of u: %s' % (n, m, 360.0 * m / h, uf, float(mp.atanh(uf)) if uf < 1 else float('inf'), (1 - uf) / (1 + uf), mpu.as_expr()))
check('B4 E6: its first angle 2 pi/12 gives u = 1/2 exactly: tanh(phi) = 1/2, phi = (1/2) ln 3, N = 1/3, omega = 3/4; its second (m = 4) u = sqrt3/2; these are the only rational u or u^2 among E6, E7, E8 besides 0 and 1 (E6 m = 3 is not an exponent)',
      sp.sin(2 * sp.pi / 12) == sp.Rational(1, 2) and sp.sin(2 * sp.pi * 4 / 12) == sp.sqrt(3) / 2 and 4 in expo[6])
targets = {'stage v = 3/13 (CRY-1518)': 3 / 13, 'stage v = sqrt3/7': sqrt(3) / 7, 'stage v = 1/5': 0.2, 'E17 tanh eta = 4 sqrt7/11 (CRY-1907)': 4 * sqrt(7) / 11, 'E17 sech = 3/11': 3 / 11,
           'E17 tanh(eta/2) = 2/sqrt7': 2 / sqrt(7)}
for n in (10, 11, 12, 13, 16, 17): targets['tanh(ln lambda_%d)' % n] = float(mp.tanh(ETA[n])); targets['tanh(ln lambda_%d / 2)' % n] = float(mp.tanh(ETA[n] / 2))
near = {name: min(((abs(val - u), key) for key, u in US.items())) for name, val in targets.items()}
check('B4 none of the Lorentzian boosts on file equals a Coxeter angle of E6, E7, E8 under u = sin(theta) = tanh(phi): smallest distance > 1e-3 (digits; by hand: Niven for the rational ones; tanh(ln lambda) has imaginary conjugates)',
      all(d > 1e-3 for d, _ in near.values()), {k: ('%.4f' % d, key) for k, (d, key) in near.items()})
note('B4 the modem map applied to the leaving pair: phi(E8) = artanh sin(2 pi/30) = %.6f, phi(E7) = %.6f, phi(E6) = %.6f against eta_10 = %.6f, eta_11 = %.6f, eta_12 = %.6f' % (
    float(mp.atanh(mp.sin(2 * mp.pi / 30))), float(mp.atanh(mp.sin(2 * mp.pi / 18))), float(mp.atanh(mp.sin(2 * mp.pi / 12))), float(ETA[10]), float(ETA[11]), float(ETA[12])), 'no equality')

# ================================================================ C. the join
say('\n== C. the dictionary, and a worth for clusters kept apart')
for n in (8, 9, 10, 12, 16, 17):
    if n == 8: say('  n = 8 : discrete W(E8), order 696729600, turn of angle 2 pi/30 (z^2 = -(2 pi/30)^2); continuous side: none (definite), angles only: u = sin 12, 24, 48, 84 degrees')
    elif n == 9: say('  n = 9 : discrete: nine finite crystals of rank 8 (E8, D8, A8, E7+A1, ...) all on the roots modulo delta; no clock line; continuous: z = 0, the shear (the stack); the modem')
    else:
        k = n - 8; r9 = TABLE_A[n][8]
        say('  n = %-2d: discrete: nine crystals; node 9: %s, group W(E8) x S_%d of order 696729600 x %d, clock N with <N,N> = %d (w_9 = N/%d);  continuous: signature (%d,1), %d null links, boost of the turn eta_n = ln lambda_n = %.8f (cosh = %.8f); rapidity from N to the Weyl vector: cosh^2 = %s'
            % (n, r9['type'], k, factorial(k), -k * (k - 1), k - 1, n - 9, k, float(ETA[n]), float(mp.cosh(ETA[n])), r9['cosh2rho']))
# nucleon roots (as run 2168, tick's frame)
R = np.array(e8.ROOTS, dtype=np.int64); CA = np.array(e8.CARTAN, dtype=np.int64); G = R @ CA @ R.T
ROOTS = [tuple(int(x_) for x_ in r) for r in R]; IDX = {r: i for i, r in enumerate(ROOTS)}
ridx = lambda v: IDX.get(tuple(int(x_) for x_ in v), -1)
Wp = np.array([ridx(Wlin @ R[i]) for i in range(240)]); THETA = np.array(e8.THETA, dtype=np.int64)
def orbit(r):
    o = [int(r)]
    while Wp[o[-1]] != r: o.append(int(Wp[o[-1]]))
    return o
Fd = np.array([tick.day_sum(ROOTS[i]) for i in range(240)])
cyc5 = [r for r in range(240) if len(orbit(r)) == 5 and Fd[r] == -6 and all(G[r, s] == 1 for s in orbit(r)[1:])]
H5 = orbit(min(cyc5))
f3 = [r for r in range(240) if sorted(int(x_) for x_ in G[r, H5]) == [0, 0, 1, 1, 1]]
def EO(r):
    s, e, o = r, 0, 0
    for tt in range(30):
        s = Wp[s]; b = int(R[s] @ CA @ THETA)
        if tt % 2 == 0: e += b
        else: o += b
    return (e, o)
PRt = [r for r in f3 if EO(r) == (-9, 6)]; NRt = [r for r in f3 if EO(r) == (6, -9)]
assert len(PRt) == 10 and len(NRt) == 10
fours = [(p, p2, nn, n2) for p, p2 in itertools.combinations(PRt, 2) for nn, n2 in itertools.combinations(NRt, 2)
         if all(G[a, b] == 0 for a, b in itertools.combinations((p, p2, nn, n2), 2))]
assert len(fours) == 30
def worth(members, occ):
    """-|sum (a_i + n_j(i))|^2 with occ = link of each member: = (A^2 - sum m_j^2) - |sum a|^2."""
    s = sum(R[m] for m in members); s2 = int(s @ CA @ s)
    A = len(members); mj = C(occ)
    return A * A - sum(v * v for v in mj.values()) - s2, s2
deut = C(); trit = C()
for p in PRt:
    for nn in NRt:
        deut[(int(G[p, nn]),) + worth((p, nn), (0, 1))] += 1
for p in PRt:
    for nn, n2 in itertools.combinations(NRt, 2):
        gr = tuple(sorted((int(G[p, nn]), int(G[p, n2])))) + (int(G[nn, n2]),)
        trit[(gr,) + worth((p, nn, n2), (0, 1, 2))] += 1
fourw = C(worth(fo, (0, 1, 2, 3)) for fo in fours)
note('C2 pairs proton + neutron by (<p,n>, worth apart, |p+n|^2): count', sorted(deut.items()))
note("C2 triples p + n + n' by ((<p,n>,<p,n'>),<n,n'>), worth apart, |sum|^2): count", sorted(trit.items()))
note('C2 closed fours (worth apart, |sum|^2): count', sorted(fourw.items()))
dA2 = [k_ for k_ in deut if k_[0] == -1]
check('C2 worth with every member on its own link, Wth = -|sum (a_i + n_j(i))|^2 = A(A-1) - |sum a_i|^2: a linked pair (<p,n> = -1, the A2 deuteron of CRY-1898): 0 (the sum is NULL); a closed four: 12 - 8 = 4; with all members on ONE link it is -|sum a|^2 = -2, .., -8',
      all(k_[1] == 0 and k_[2] == 2 for k_ in dA2) and len(dA2) >= 1 and set(fourw) == {(4, 8)}, (dA2, sorted(fourw)))
chain = [k_ for k_ in trit if k_[0] == (-1, -1, 1)]
tr_ex = next((p, nn, n2) for p in PRt for nn, n2 in itertools.combinations(NRt, 2) if (int(G[p, nn]), int(G[p, n2]), int(G[nn, n2])) == (-1, -1, 1))
cl = [tuple(int(x_) for x_ in R[i]) for i in tr_ex]; span = set(cl) | {tuple(-x_ for x_ in v) for v in cl}
grow = True
while grow:
    grow = False
    for a_ in list(span):
        for b_ in list(span):
            if f8(a_, b_) == -1:
                c_ = tuple(u_ + v_ for u_, v_ in zip(a_, b_))
                if c_ not in span: span.add(c_); grow = True
note("C2 the triton: p linked to n and to n' (<p,n> = <p,n'> = -1, <n,n'> = +1); the roots it generates", rootsys(sorted(span), f8, C8)[0])
note('C2 the triton class: (Gram class, worth apart, |sum|^2)', chain)
# the same on the definite side: members at the weights pi_j = n_j - N/4 of the crystal E8 + A3 (norm 3/4, mutual -1/4)
def crystal(A_, s2): return Fr(s2) + Fr(3, 4) * A_ - Fr(1, 4) * A_ * (A_ - 1)
note('C2 definite reading (projection on N-perp = E8 + A3): |sum (a_i + pi_j(i))|^2 for deuteron, triton, closed four; and E^2 = (3A)^2/12; worth = E^2 - that',
     [(str(crystal(A_, s2)), str(Fr(9 * A_ * A_, 12)), str(Fr(9 * A_ * A_, 12) - crystal(A_, s2))) for A_, s2 in ((2, 2), (3, 4), (4, 8))])
note('C2 links part alone (A members on A different links, A <= 4): m^2 = A(A - 1) = 0, 2, 6, 12; speed against N: v^2 = 1 - 4(A-1)... as cosh^2 = 9A^2/(12 A(A-1))', [(A_, str(Fr(9 * A_ * A_, 12 * A_ * (A_ - 1)))) for A_ in (2, 3, 4)])
note('C2 GUIDE only: measured binding energies 2.2246 : 8.4818 : 28.2957 MeV = 1 : 3.813 : 12.720 (d, t, He-4; values as in run 2165/CRY-1898, not opened again); worth apart = 0 : %s : 4; definite reading 3 : 19/4 : 8; links part 2 : 6 : 12' % (sorted({k_[1] for k_ in chain}),), 'no match; the deuteron is null')
five = 25 - (4 + 1 + 1 + 1)
note('C2 occupation term A^2 - sum m_j^2 = 2 x (pairs of members on different links) on four links for A = 1..8, members spread evenly', [A_ * A_ - sum(v * v for v in C(i % 4 for i in range(A_)).values()) for A_ in range(1, 9)])

say('\nchecks: %d, failing: %d %s;  %.1f s' % (sum(1 for v in RES.values() if 'ok' in v), len(FAILS), FAILS, time.time() - T0))
json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
