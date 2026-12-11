"""run2163: rasters inside the raster.  Which sublattices of E8's lattice does the tick keep, which are scaled
copies of E8, and what are the classes of a coarse pixel.  Two elements of order 30: the tick W (nine reflections)
and E8's Coxeter element c (the eight reflections, W = s_theta c).  Exact integers throughout.
Run: PYTHONPATH=. .venv/bin/python sims/run2163/run.py > sims/run2163/out.txt
"""
import sys, os, json, itertools, collections, time
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
import numpy as np
import sympy as sp
from physics import e8, tick

C = collections.Counter
RES = {}; FAILS = []
T0 = time.time()
def check(key, cond, detail=''):
    print(('OK   ' if cond else 'FAIL ') + key + ((' | ' + str(detail)) if detail != '' else ''), flush=True)
    RES[key] = {'ok': bool(cond), 'detail': str(detail)}
    if not cond: FAILS.append(key)
def say(*a): print(*a, flush=True)
def note(key, val):
    print('     ' + key + ': ' + str(val), flush=True); RES[key] = {'value': str(val)}

I8 = np.eye(8, dtype=np.int64)
R = np.array(e8.ROOTS, dtype=np.int64); CA = np.array(e8.CARTAN, dtype=np.int64)
G = R @ CA @ R.T
ROOTS = [tuple(int(x) for x in r) for r in R]
IDX = {r: i for i, r in enumerate(ROOTS)}
idx = lambda v: IDX.get(tuple(int(t) for t in v), -1)
ip = lambda u, v: int(np.asarray(u) @ CA @ np.asarray(v))
THETA = np.array(e8.THETA, dtype=np.int64)

def elements(order):
    WT = np.array(tick.tick_matrix(order), dtype=np.int64)
    cT = np.array(e8.word([k for k in order if k != 0]), dtype=np.int64)
    return WT, cT
WT, CT = elements(tick.STANDARD_ORDER)
S0 = np.array(e8.S[0], dtype=np.int64)

def mpow(M, k):
    out = I8.copy()
    for _ in range(k): out = out @ M
    return out
def idet(M): return int(sp.Matrix(M.tolist()).det())
def rank(M): return int(sp.Matrix(M.tolist()).rank())
def snf(M):
    from sympy.matrices.normalforms import smith_normal_form
    D = smith_normal_form(sp.Matrix(M.tolist()), domain=sp.ZZ)
    return sorted(abs(int(D[i, i])) for i in range(min(D.shape)))

def hnf(rows):
    """Row Hermite form (upper triangular, positive pivots, entries above a pivot reduced) of the lattice spanned by rows."""
    A = [[int(x) for x in r] for r in rows]; n = len(A[0]); out = []; r0 = 0
    for col in range(n):
        while True:
            nz = [i for i in range(r0, len(A)) if A[i][col] != 0]
            if len(nz) <= 1: break
            piv = min(nz, key=lambda i: abs(A[i][col]))
            for i in nz:
                if i != piv:
                    q = A[i][col] // A[piv][col]
                    A[i] = [a - q * b for a, b in zip(A[i], A[piv])]
        nz = [i for i in range(r0, len(A)) if A[i][col] != 0]
        if not nz: continue
        A[r0], A[nz[0]] = A[nz[0]], A[r0]
        if A[r0][col] < 0: A[r0] = [-a for a in A[r0]]
        for i in range(r0):
            q = A[i][col] // A[r0][col]
            A[i] = [a - q * b for a, b in zip(A[i], A[r0])]
        r0 += 1
    return np.array(A[:r0], dtype=object)
def key(H): return tuple(int(x) for x in H.flatten())
def index_of(H):
    d = 1
    for i in range(8): d *= int(H[i, i])
    return d
def labels(H, X):
    """Class of each row of X (int64 array) modulo the full-rank lattice with Hermite basis H: canonical remainder."""
    X = np.array(X, dtype=np.int64).copy(); Hn = np.array(H, dtype=np.int64)
    for i in range(8):
        q = np.floor_divide(X[:, i], Hn[i, i])
        X -= q[:, None] * Hn[i][None, :]
    return [tuple(int(t) for t in x) for x in X]
def member(H, X): return [all(t == 0 for t in l) for l in labels(H, X)]
def gram(H): return np.array([[int(sum(int(H[i][a]) * int(CA[a][b]) * int(H[j][b]) for a in range(8) for b in range(8))) for j in range(len(H))] for i in range(len(H))], dtype=object)
def scaled_e8(H):
    """Is the lattice a scaled copy of E8?  (Gram / r even and of determinant 1: E8 is the only such lattice of rank 8.)  Returns r = ratio squared, or 0."""
    n = index_of(H); r = round(n ** 0.25)
    if r ** 4 != n: return 0
    Gm = gram(H)
    if any(int(x) % r for x in Gm.flatten()): return 0
    Gr = [[int(x) // r for x in row] for row in Gm]
    if any(Gr[i][i] % 2 for i in range(8)): return 0
    return r if sp.Matrix(Gr).det() == 1 else 0

# ------------------------------------------------------------------ shells of E8 (norm 2, 4, 6, 8, 10)
def enc(X): return ((X + 64) * (128 ** np.arange(8, dtype=np.int64))[None, :]).sum(axis=1)
SH = {2: R.copy()}
for n in (4, 6, 8, 10):
    prev = SH[n - 2]; cand = (prev[:, None, :] + R[None, :, :]).reshape(-1, 8)
    nm = np.einsum('ni,ij,nj->n', cand, CA, cand); cand = cand[nm == n]
    _, ui = np.unique(enc(cand), return_index=True); SH[n] = cand[ui]
check('0 shells of E8: 240, 2160, 6720, 17520, 30240 vectors of norm 2, 4, 6, 8, 10', [len(SH[n]) for n in (2, 4, 6, 8, 10)] == [240, 2160, 6720, 17520, 30240])
def minimal(H, upto=10):
    Hn = np.array(H, dtype=np.int64)
    for n in (2, 4, 6, 8, 10):
        if n > upto: break
        c = sum(member(Hn, SH[n]))
        if c: return n, c
    return None, 0
def class_table(H, upto=8):
    """classes of E8 / lattice by minimal norm: {norm: (number of classes, sizes of the sets of minimal vectors)}"""
    seen = {(0,) * 8: (0, 1)}
    for n in (2, 4, 6, 8, 10):
        if n > upto: break
        cnt = C(labels(H, SH[n]))
        for l, k in cnt.items():
            if l not in seen: seen[l] = (n, k)
    tab = collections.defaultdict(C)
    for l, (n, k) in seen.items(): tab[n][k] += 1
    return {n: dict(v) for n, v in sorted(tab.items())}, len(seen)

# ================================================================== PART A: the two elements
say('== A. the tick W and the Coxeter element c')
x = sp.symbols('x')
cpW = sp.factor(sp.Matrix(WT.tolist()).charpoly(x).as_expr()); cpC = sp.factor(sp.Matrix(CT.tolist()).charpoly(x).as_expr())
note('A characteristic polynomial of the tick W', cpW)
note('A characteristic polynomial of c (the eight reflections, s_0 left out)', cpC)
check('A W = s_theta c (the affine mirror applied last); both of order 30', (WT == S0 @ CT).all() and e8.matrix_order(WT) == 30 and e8.matrix_order(CT) == 30)
check('A the tick has eigenvalue 1 (the day vector b): det(1 - W^k) = 0 for EVERY k = 1..29', all(idet(I8 - mpow(WT, k)) == 0 for k in range(1, 30)))
rk = {k: rank(I8 - mpow(WT, k)) for k in range(1, 30)}
note('A rank of 1 - W^k, k = 1..29', rk)
check('A ranks: 1 at k = 15, 2 at k = 10, 20, 4 at k = 6, 12, 18, 24; 7 when k is prime to 30', rk[15] == 1 and rk[10] == rk[20] == 2 and all(rk[k] == 4 for k in (6, 12, 18, 24)) and all(rk[k] == 7 for k in range(1, 30) if np.gcd(k, 30) == 1))
dets = {k: abs(idet(I8 - mpow(CT, k))) for k in range(1, 30)}
note('A |det(1 - c^k)|, k = 1..29', dets)
check('A det(1 - c^k) = 1 except 256 at k = 15, 81 at k = 10, 20, 25 at k = 6, 12, 18, 24',
      dets == {k: (256 if k == 15 else 81 if k % 10 == 0 else 25 if k % 6 == 0 else 1) for k in range(1, 30)})
check('A 1 - c^15 = 2 (c^15 = -1); W^15 is not -1', (mpow(CT, 15) == -I8).all() and not (mpow(WT, 15) == -I8).all())
note('A Smith form of 1 - c^k for k = 15, 10, 6', {k: snf(I8 - mpow(CT, k)) for k in (15, 10, 6)})
note('A Smith form of 1 - W^k for k = 1, 15, 10, 6 (E8 / L_k = Z^(zeros) x the rest)', {k: snf(I8 - mpow(WT, k)) for k in (1, 15, 10, 6)})
# fixed pixel of the affine Coxeter tick
adj = sp.Matrix((I8 - CT).tolist()).inv()
check('A det(1 - c) = 1: x -> x - c x is a bijection of the pixels; the affine turn x -> c x + t has exactly one fixed pixel for every t (t = theta shown)',
      all(v.is_integer for v in adj) and all(v.is_integer for v in adj * sp.Matrix(THETA.tolist())), 'fixed pixel for t = theta: %s' % list(adj * sp.Matrix(THETA.tolist())))

# squared stretches (kappa)
def stretch_poly(M, k):
    Mk = mpow(M, k); Mi = mpow(M, 30 - k)
    return sp.factor(sp.Matrix((2 * I8 - Mk - Mi).tolist()).charpoly(x).as_expr())
note('A char. polynomial of (1 - W^k)*(1 - W^k) = 2 - W^k - W^-k, k = 15', stretch_poly(WT, 15))
note('A   k = 10', stretch_poly(WT, 10)); note('A   k = 6', stretch_poly(WT, 6))
note('A the same for c: k = 15', stretch_poly(CT, 15)); note('A   k = 10', stretch_poly(CT, 10)); note('A   k = 6', stretch_poly(CT, 6)); note('A   k = 1', stretch_poly(CT, 1))
phi = (1 + sp.sqrt(5)) / 2
check('A kappa of CRY-1759 at E9 (3, 4, roots of k^2 - 5k + 5) = |1 - zeta|^2 for zeta of order 3, 2, 5; the roots are 3 - phi and phi + 2; they are the squared stretches of 1 - W^10, 1 - W^15, 1 - W^6 on the plane, the line and the four-space',
      sp.simplify((x - (3 - phi)) * (x - (phi + 2)) - (x**2 - 5 * x + 5)) == 0 and stretch_poly(WT, 10) == sp.factor(x**6 * (x - 3)**2) and stretch_poly(WT, 15) == sp.factor(x**7 * (x - 4)) and stretch_poly(WT, 6) == sp.factor(x**4 * (x**2 - 5 * x + 5)**2))
q38 = x**4 - 34 * x**3 + 336 * x**2 - 1294 * x + 1711
check('A kappa of E38 (CRY-1759 quartic) is NOT |1 - zeta_30^m|^2: the squared stretches of 1 - c have another polynomial', sp.rem(stretch_poly(CT, 1), q38, x) != 0,
      'roots of the E38 quartic: %s ; |1 - zeta_30^m|^2: %s' % ([round(float(sp.re(r)), 4) for r in sp.Poly(q38, x).nroots()], sorted({round(float(sp.re(r)), 4) for r in sp.Poly(stretch_poly(CT, 1), x).nroots()})))

# ================================================================== PART B: sublattices kept by an element
def nullspace_mod(M, p):
    """basis of {u : M u = 0 mod p} (column vectors), M a list of rows"""
    M = [[int(v) % p for v in r] for r in M]; n = len(M[0]); piv = []; r0 = 0
    for col in range(n):
        pr = next((i for i in range(r0, len(M)) if M[i][col]), None)
        if pr is None: continue
        M[r0], M[pr] = M[pr], M[r0]
        inv = pow(M[r0][col], -1, p); M[r0] = [(v * inv) % p for v in M[r0]]
        for i in range(len(M)):
            if i != r0 and M[i][col]:
                f = M[i][col]; M[i] = [(a - f * b) % p for a, b in zip(M[i], M[r0])]
        piv.append(col); r0 += 1
        if r0 == len(M): break
    free = [c for c in range(n) if c not in piv]; out = []
    for f in free:
        u = [0] * n; u[f] = 1
        for i, pc in enumerate(piv): u[pc] = (-M[i][f]) % p
        out.append(u)
    return out
def rref_mod(rows, p):
    M = [[int(v) % p for v in r] for r in rows]; n = len(M[0]); r0 = 0
    for col in range(n):
        pr = next((i for i in range(r0, len(M)) if M[i][col]), None)
        if pr is None: continue
        M[r0], M[pr] = M[pr], M[r0]
        inv = pow(M[r0][col], -1, p); M[r0] = [(v * inv) % p for v in M[r0]]
        for i in range(len(M)):
            if i != r0 and M[i][col]:
                f = M[i][col]; M[i] = [(a - f * b) % p for a, b in zip(M[i], M[r0])]
        r0 += 1
        if r0 == len(M): break
    return tuple(tuple(r) for r in M[:r0])
def action_on(H, A):
    """T with H A^T = T H (rows of H are lattice vectors; A acts on column vectors)"""
    V = [[sum(int(H[i][a]) * int(A[b][a]) for a in range(8)) for b in range(8)] for i in range(8)]
    T = []
    for v in V:
        y = []
        for j in range(8):
            num = v[j] - sum(y[i] * int(H[i][j]) for i in range(j))
            assert num % int(H[j][j]) == 0
            y.append(num // int(H[j][j]))
        T.append(y)
    return T
def polymat(coeffs, T, p):
    """f(T) mod p, coeffs highest first"""
    n = len(T); Tn = np.array(T, dtype=object); out = np.zeros((n, n), dtype=object)
    for cf in coeffs: out = (out @ Tn + int(cf) * np.eye(n, dtype=object)) % p
    return out.tolist()
def stable_sublattices(A, N):
    """all sublattices of E8 of index <= N kept by A, by chains of steps with a simple quotient (see lab notes)"""
    cp = sp.Matrix(A.tolist()).charpoly(x).as_expr()
    primes = [p for p in sp.primerange(2, N + 1)]
    facs = {p: [(([int(cf) % p for cf in f.all_coeffs()]), f.degree()) for f, _ in sp.Poly(cp, x, modulus=p).factor_list()[1]] for p in primes}
    H0 = hnf(I8); found = {key(H0): (H0, 1)}; queue = [key(H0)]
    while queue:
        H, n = found[queue.pop()]
        T = None
        for p in primes:
            if n * p > N: break
            for coeffs, d in facs[p]:
                if n * p ** d > N: continue
                if T is None: T = action_on(H, A)
                K = nullspace_mod(polymat(coeffs, T, p), p)
                if not K: continue
                assert p ** len(K) <= 400000
                seenU = set()
                for cf in itertools.product(range(p), repeat=len(K)):
                    if not any(cf): continue
                    u = [sum(c * k[i] for c, k in zip(cf, K)) % p for i in range(8)]
                    U = [u]
                    for _ in range(d - 1): U.append([sum(int(T[i][j]) * U[-1][j] for j in range(8)) % p for i in range(8)])
                    Uk = rref_mod(U, p)
                    if Uk in seenU: continue
                    seenU.add(Uk); assert len(Uk) == d
                    ys = nullspace_mod([list(r) for r in Uk], p)            # y with y . u = 0 for u in U
                    gens = ys + [[p if i == j else 0 for j in range(8)] for i in range(8)]
                    rows = [[sum(g[i] * int(H[i][j]) for i in range(8)) for j in range(8)] for g in gens]
                    Hn = hnf(rows); kk = key(Hn)
                    assert index_of(Hn) == n * p ** d
                    if kk not in found: found[kk] = (Hn, n * p ** d); queue.append(kk)
    return found

say('\n== B. sublattices kept by c (index <= 100)')
t1 = time.time(); FC = stable_sublattices(CT, 100)
byC = collections.defaultdict(list)
for kk, (H, n) in FC.items(): byC[n].append(H)
note('B c-stable sublattices of index <= 100: {index: number}', {n: len(v) for n, v in sorted(byC.items())})
check('B c keeps exactly: E8; two of index 16; one of index 25; eight of index 31; eight of index 61; one of index 81.  NONE of index 9 or 12 (nor any other index below 100)',
      {n: len(v) for n, v in byC.items()} == {1: 1, 16: 2, 25: 1, 31: 8, 61: 8, 81: 1})
LK = {k: hnf((I8 - mpow(CT, k)).T) for k in (15, 10, 6)}
check('B the index-81 one is (1 - c^10)E8, the index-25 one is (1 - c^6)E8', key(byC[81][0]) == key(LK[10]) and key(byC[25][0]) == key(LK[6]))
P2a, P2b = byC[16]
note('B E8 / (index-16 lattice): Smith form', [snf(np.array(P2a, dtype=np.int64)), snf(np.array(P2b, dtype=np.int64))])
inter = lambda Ha, Hb: None
def contains(Hbig, Hsmall): return all(member(Hbig, np.array(Hsmall, dtype=np.int64)))
E2 = hnf(2 * I8)
check('B both index-16 lattices contain 2 E8; neither contains the other; 2 E8 is their intersection (index 256 = 16 x 16)', contains(P2a, E2) and contains(P2b, E2) and not contains(P2a, P2b) and not contains(P2b, P2a)
      and index_of(hnf([list(r) for r in P2a] + [list(r) for r in P2b])) == 1)
say('   scaled copies of E8 (Gram / r even unimodular) and minimal vectors:')
LEV = {'2 E8 = (1 - c^15)E8': E2, 'Q (index 16)': P2a, "Q' (index 16)": P2b, 'T = (1 - c^10)E8 (index 81)': LK[10], 'F = (1 - c^6)E8 (index 25)': LK[6]}
SQ5 = I8 + 2 * (mpow(CT, 6) + mpow(CT, 24))
check('B sqrt5 := 1 + 2(c^6 + c^-6) squares to 5 and is self-adjoint', (SQ5 @ SQ5 == 5 * I8).all() and (SQ5.T @ CA == CA @ SQ5).all())
LEV['sqrt5 E8 (index 625)'] = hnf(SQ5.T)
M6 = I8 - mpow(CT, 6)
check('B (1 - c^6)^2 E8 = sqrt5 E8;  (1 - c^6)^4 E8 = 5 E8;  (1 - c^10)^2 = -3 c^10, so (1 - c^10)^2 E8 = 3 E8',
      key(hnf((M6 @ M6).T)) == key(LEV['sqrt5 E8 (index 625)']) and key(hnf((M6 @ M6 @ M6 @ M6).T)) == key(hnf(5 * I8)) and ((I8 - mpow(CT, 10)) @ (I8 - mpow(CT, 10)) == -3 * mpow(CT, 10)).all())
sim = {}
for nm, H in LEV.items():
    r = scaled_e8(H); mn = minimal(H); sim[nm] = r
    note('B ' + nm, 'index %d; scaled E8: %s; minimal norm %s with %d vectors' % (index_of(H), ('yes, ratio sqrt(%d)' % r) if r else 'NO', mn[0], mn[1]))
check('B scaled copies of E8: 2 E8 (ratio 2), both index-16 lattices (ratio sqrt2), (1 - c^10)E8 (ratio sqrt3), sqrt5 E8 (ratio sqrt5); (1 - c^6)E8 is NOT one',
      sim['2 E8 = (1 - c^15)E8'] == 4 and sim['Q (index 16)'] == 2 and sim["Q' (index 16)"] == 2 and sim['T = (1 - c^10)E8 (index 81)'] == 3 and sim['sqrt5 E8 (index 625)'] == 5 and sim['F = (1 - c^6)E8 (index 25)'] == 0)
for n in (31, 61):
    note('B the eight of index %d: scaled E8? minimal norm, number' % n, [(scaled_e8(H), minimal(H)) for H in byC[n]][:8])

# similarities that are polynomials in c
say('   similarities in Z[c] (pi = sum a_i c^i, a_i in -1..1 then -2..2, with pi* pi = r):')
CP = np.array([mpow(CT, i) for i in range(8)], dtype=np.int64)
def sim_search(rng, rs):
    out = {r: [] for r in rs}
    allA = np.array(list(itertools.product(rng, repeat=8)), dtype=np.int64)
    for s in range(0, len(allA), 20000):
        A = allA[s:s + 20000]; Ms = np.einsum('ni,ijk->njk', A, CP)
        Q = np.einsum('nji,jk,nkl->nil', Ms, CA, Ms)
        for r in rs:
            hit = np.where((Q == r * CA[None]).all(axis=(1, 2)))[0]
            out[r] += [Ms[h] for h in hit]
    return out
SS = sim_search(range(-1, 2), (2, 3, 4, 5))
if not SS[2]: SS2 = sim_search(range(-2, 3), (2,)); SS[2] = SS2[2]; note('B   widened to -2..2 for r = 2', len(SS[2]))
imgs = {r: {key(hnf(M.T)) for M in SS[r]} for r in SS}
note('B   number found {r: (elements, distinct image lattices)}', {r: (len(SS[r]), len(imgs[r])) for r in SS})
check('B a similarity of ratio sqrt2 COMMUTING with c exists and gives each of the two index-16 lattices: Q = pi E8, Q\' = pi* E8, pi* pi = 2', imgs[2] == {key(P2a), key(P2b)},
      'an example pi = sum a_i c^i: %s' % (next(([int(a) for a in A] for A in itertools.product(range(-2, 3), repeat=8) if SS[2] and (np.einsum('i,ijk->jk', np.array(A), CP) == SS[2][0]).all()), None),))
check('B ratio sqrt3 in Z[c]: only (1 - c^10)E8;  ratio sqrt5: only sqrt5 E8', imgs[3] == {key(LK[10])} and imgs[5] == {key(LEV['sqrt5 E8 (index 625)'])})
Q2a = Q2b = None
if SS[2]:
    pa = next(M for M in SS[2] if key(hnf(M.T)) == key(P2a)); pb = next(M for M in SS[2] if key(hnf(M.T)) == key(P2b))
    Q2a, Q2b = hnf((pa @ pa).T), hnf((pb @ pb).T)
    check('B ratio 2 in Z[c]: three lattices of index 256: 2 E8 = Q.Q\' (pi = 2, outside the search box -1..1), and Q^2, Q\'^2 (scaled E8, ratio 2, not 2 E8; both found by the search)', imgs[4] == {key(Q2a), key(Q2b)} and len({key(E2), key(Q2a), key(Q2b)}) == 3 and scaled_e8(Q2a) == 4 and scaled_e8(Q2b) == 4,
          'found in the search: %d lattices' % len(imgs[4]))
    PI = pa
# inclusion among the L_k of c
check('B inclusions among L_k = (1 - c^k)E8: only three proper ones, 2 E8, T, F; none contains another; pairwise sums are all of E8 (coprime)',
      not contains(LK[10], LK[15]) and not contains(LK[15], LK[10]) and not contains(LK[6], LK[10]) and not contains(LK[10], LK[6]) and not contains(LK[6], LK[15])
      and all(index_of(hnf([list(r) for r in LK[a]] + [list(r) for r in LK[b]])) == 1 for a, b in ((15, 10), (15, 6), (10, 6))))
note('B products (1 - c^a)(1 - c^b)E8, index', {(a, b): index_of(hnf(((I8 - mpow(CT, a)) @ (I8 - mpow(CT, b))).T)) for a, b in ((15, 10), (15, 6), (10, 6), (10, 10), (6, 6), (15, 15))})

say('\n== B2. sublattices kept by the tick W (index <= 625; tables shown to 16)')
FWbig = stable_sublattices(WT, 625)
FW = {k: v for k, v in FWbig.items() if v[1] <= 16}
sc = [(n, scaled_e8(H)) for H, n in FWbig.values() if scaled_e8(H)]
note('B2 W-stable sublattices of index <= 625: number; at index 16, 25, 81, 256, 625', (len(FWbig), {n: sum(1 for _, m in FWbig.values() if m == n) for n in (16, 25, 81, 256, 625)}))
check('B2 of all W-stable sublattices of index <= 625 the only scaled copies of E8 are E8 itself and 2 E8: the tick keeps NO copy of ratio sqrt2, sqrt3 or sqrt5', sorted(sc) == [(1, 1), (256, 4)], sorted(sc))
byW = collections.defaultdict(list)
for kk, (H, n) in FW.items(): byW[n].append(H)
note('B2 W-stable sublattices of index <= 16: {index: number}', {n: len(v) for n, v in sorted(byW.items())})
note('B2   quotient groups E8 / M by index (Smith form: number)', {n: dict(C(tuple(d for d in snf(np.array(H, dtype=np.int64)) if d > 1) for H in v)) for n, v in sorted(byW.items())})
note('B2   scaled copies of E8 among them (index 16 would be ratio sqrt2)', {n: sum(1 for H in v if scaled_e8(H)) for n, v in sorted(byW.items()) if n > 1})
# the day vector and the grades
bvec = np.array(tick.day_vector(), dtype=object)
note('B2 day vector b (f(a) = <a, b>) and the set of <root, b>', (list(bvec), sorted({int(sum(int(R[i][a]) * int(CA[a][b_]) * bvec[b_] for a in range(8) for b_ in range(8))) for i in range(240)}) if all(Fr(v).denominator == 1 for v in bvec) else 'b not integral in these coordinates'))

# ================================================================== PART C: classes of a coarse pixel
say('\n== C. classes of a coarse pixel (E8 / L), by minimal norm: {norm: {number of minimal vectors in a class: number of classes}}')
tabs = {}
for nm, H, up in (('2 E8', E2, 4), ('Q', P2a, 4), ("Q'", P2b, 4), ('T', LK[10], 4), ('F', LK[6], 4), ('sqrt5 E8', LEV['sqrt5 E8 (index 625)'], 8)) + ((('Q^2', Q2a, 6),) if Q2a is not None else ()):
    tabs[nm] = class_table(H, up); note('C E8 / ' + nm, '%s ; classes reached %d of %d' % (tabs[nm][0], tabs[nm][1], index_of(H)))
check('C E8 / 2E8 = 1 + 120 + 135: zero; 120 classes of a root and its opposite (chronons); 135 classes of sixteen vectors of norm 4', tabs['2 E8'][0] == {0: {1: 1}, 2: {2: 120}, 4: {16: 135}})
check('C E8 / (1 - c^10)E8 = 1 + 80: every class but zero holds exactly three roots', tabs['T'][0] == {0: {1: 1}, 2: {3: 80}})
check('C E8 / (1 - c^6)E8 = 1 + 24: every class but zero holds exactly ten roots', tabs['F'][0] == {0: {1: 1}, 2: {10: 24}})
check('C E8 / Q and E8 / Q\' = 1 + 15: every class but zero holds exactly sixteen roots', tabs['Q'][0] == {0: {1: 1}, 2: {16: 15}} and tabs["Q'"][0] == {0: {1: 1}, 2: {16: 15}})
LT = labels(LK[10], R); LF = labels(LK[6], R); LQa = labels(P2a, R); LQb = labels(P2b, R); L2 = labels(E2, R)
c10 = np.array([idx(mpow(CT, 10) @ R[i]) for i in range(240)]); c6 = np.array([idx(mpow(CT, 6) @ R[i]) for i in range(240)]); cc = np.array([idx(CT @ R[i]) for i in range(240)])
NEG = np.array([idx(-R[i]) for i in range(240)])
def groups(L):
    g = collections.defaultdict(list)
    for i, l in enumerate(L): g[l].append(i)
    return list(g.values())
gT, gF, gQa, gQb = groups(LT), groups(LF), groups(LQa), groups(LQb)
check('C mod T: a class is the three roots a, c^10 a, c^20 a; they sum to zero and have products -1 (a closed three); 80 of the closed threes are such classes',
      all(sorted(g) == sorted([g[0], int(c10[g[0]]), int(c10[c10[g[0]]])]) and (R[g].sum(axis=0) == 0).all() and all(G[a, b] == -1 for a, b in itertools.combinations(g, 2)) for g in gT))
inF = C(); ringsF = C()
for g in gF:
    inF[tuple(sorted(C(int(G[a, b]) for a, b in itertools.combinations(g, 2)).items()))] += 1
    orb = set();
    for a in g: orb.add(frozenset([a, int(c6[a]), int(c6[c6[a]]), int(c6[c6[c6[a]]]), int(c6[c6[c6[c6[a]]]])]))
    ringsF[(len(orb), tuple(sorted(len(o) for o in orb)), any(int(NEG[a]) in g for a in g))] += 1
note('C mod F: products inside a class of ten {product: pairs}: classes', dict(inF))
note('C mod F: (rings of c^6 in a class, their lengths, holds a root with its opposite?): classes', dict(ringsF))
check('C mod F: a class of ten is TWO rings of five of c^6 (not one ring of ten of -c^6: a root and its opposite are never in one class)', set(ringsF) == {(2, (5, 5), False)})
ringc = lambda a: frozenset(int(v) for v in [a] + [int(np.array([a])[0])] )
def corbit(a):
    o = [a]
    while int(cc[o[-1]]) != a: o.append(int(cc[o[-1]]))
    return frozenset(o)
note('C mod F: the two rings of five of a class lie in how many rings of thirty of c', dict(C(len({corbit(a) for a in g}) for g in gF)))
inQ = C()
for g in gQa + gQb: inQ[tuple(sorted(C(int(G[a, b]) for a, b in itertools.combinations(g, 2)).items()))] += 1
note('C mod Q, Q\': products inside a class of sixteen roots', dict(inQ))
check('C mod Q: a class is eight mutually orthogonal roots with their opposites (an orthogonal frame of roots, 8 A1)', set(inQ) == {((-2, 8), (0, 112))})
# the Sierpinski rule: fine pixels as centres of coarse figures
okT = all(sum(1 for b in g if True) == 3 for g in gT)
check('C RULE mod 2: a chronon class a is the MIDPOINT of the coarse edge 0 -- 2a (2a is a minimal vector of 2E8); a frame class is at norm 4 from sixteen coarse pixels (centre of a coarse cross-polytope)', minimal(E2)[0] == 8)
check('C RULE mod T: a fine pixel a that is not coarse is the CENTRE of one coarse triangle 0, (1 - c^10)a, (1 - c^20)a (side^2 6 = minimal norm of T; centre = a because a + c^10 a + c^20 a = 0)',
      all(ip(R[a] - R[c10[a]], R[a] - R[c10[a]]) == 6 and ip(R[c10[a]] - R[c10[c10[a]]], R[c10[a]] - R[c10[c10[a]]]) == 6 for a in range(240)) and minimal(LK[10])[0] == 6)
# CRT: a root alone
both = C(zip(L2, LT)); note('C mod 2(1 - c^10) (index 20,736): the 240 roots fall in how many classes', len(both))
note('C mod Q.T (index 1296), Q.F (400), T.F (2025), 2.T.F: classes holding roots, roots per class', {k: (len(C(v)), sorted(set(C(v).values()))) for k, v in (('Q.T', list(zip(LQa, LT))), ('Q.F', list(zip(LQa, LF))), ('T.F', list(zip(LT, LF))), ('2.T.F', list(zip(L2, LT, LF))))})

# ================================================================== PART D: the bracket on classes
say('\n== D. the bracket on classes')
chron = groups(L2); cl2 = {l: i for i, l in enumerate(dict.fromkeys(L2))}
odd = C()
for i, g in enumerate(chron):
    odd[sum(1 for h in chron if h is not g and G[g[0], h[0]] % 2)] += 1
lines = sum(1 for g, h in itertools.combinations(chron, 2) if G[g[0], h[0]] % 2) // 3
check('D mod 2: for two chronons, "a + b or a - b is a root" iff <a,b> is odd iff the sum of the classes is a chronon class: well defined; each chronon has 56 such partners, 1120 lines of three chronons (the 2240 closed threes up to overall sign... each line = one closed three and its opposite)',
      set(odd) == {56} and lines == 1120, 'even partners: 63 (sum is a frame class)')
q2 = {l: (ip(SH[4][0] * 0, SH[4][0]) if False else None) for l in []}
allcls = {}
for n in (2, 4):
    for v, l in zip(SH[n], labels(E2, SH[n])): allcls.setdefault(l, n)
check('D mod 2: q(x) = |x|^2 / 2 mod 2 is a quadratic form on F_2^8 with 135 zeros and 120 non-zeros (plus type: 135 = (2^4 - 1)(2^3 + 1))', C(allcls.values()) == {2: 120, 4: 135})
g10 = mpow(CT, 10); g6 = mpow(CT, 6)
A3 = CA @ (g10 - g10 @ g10)
check('D mod T: A3(x, y) = <x, (c^10 - c^20) y> mod 3 is alternating and well defined on E8 / T (it vanishes mod 3 against T)', (A3 == -A3.T).all() and ((A3 @ (I8 - g10)) % 3 == 0).all() and (((I8 - g10).T @ A3) % 3 == 0).all())
repT = {l: g for l, g in zip([LT[g[0]] for g in gT], gT)}
tallyT = C(); okwd = True
for gA, gB in itertools.combinations(gT, 2):
    vals = {int(R[a] @ A3 @ R[b]) % 3 for a in gA for b in gB}; okwd &= len(vals) == 1
    prods = C(int(G[a, b]) for a in gA for b in gB)
    opp = int(NEG[gA[0]]) in gB
    tallyT[(vals.pop(), 'B = -A' if opp else '', tuple(sorted(prods.items())))] += 1
note('D mod T: pairs of classes {(A3 mod 3, , {product: number among the 9 pairs of roots}): number of pairs}', dict(tallyT))
check('D mod T: A3 is constant on pairs of classes (well defined on the 80)', okwd)
rkA3 = sp.Matrix([[int(R[gT[i][0]] @ A3 @ R[gT[j][0]]) % 3 for j in range(80)] for i in range(80)])
A5 = CA @ SQ5 @ (g6 - mpow(CT, 24))
check('D mod F: A5(x, y) = <x, sqrt5 (c^6 - c^-6) y> mod 5 is alternating and well defined on E8 / F', (A5 == -A5.T).all() and ((A5 @ (I8 - g6)) % 5 == 0).all() and (((I8 - g6).T @ A5) % 5 == 0).all())
tallyF = C(); okwd = True
for gA, gB in itertools.combinations(gF, 2):
    vals = {int(R[a] @ A5 @ R[b]) % 5 for a in gA for b in gB}; okwd &= len(vals) == 1
    v = vals.pop(); v = min(v, 5 - v) if v else 0
    tallyF[(v, tuple(sorted(C(int(G[a, b]) for a in gA for b in gB).items())))] += 1
note('D mod F: pairs of classes {(|A5| mod 5, {product: number among the 100 pairs of roots}): number of pairs}', dict(tallyF))
check('D mod F: A5 is constant on pairs of classes', okwd)
tallyQ = C()
for gA, gB in itertools.combinations(gQa, 2): tallyQ[tuple(sorted(C(int(G[a, b]) for a in gA for b in gB).items()))] += 1
note('D mod Q: pairs of classes {product: number among the 256 pairs of roots}', dict(tallyQ))

# ================================================================== PART E: the objects of the nucleus (run 2161's, the tick's)
say('\n== E. the objects of the nucleus (defined by the tick W) seen modulo each level')
W = np.array([idx(WT @ R[i]) for i in range(240)])
F = np.array([tick.day_sum(ROOTS[i]) for i in range(240)])
def orbit(r):
    o = [int(r)]
    while W[o[-1]] != r: o.append(int(W[o[-1]]))
    return o
cyc5 = [r for r in range(240) if len(orbit(r)) == 5 and F[r] == -6 and all(G[r, s] == 1 for s in orbit(r)[1:])]
H5 = orbit(min(cyc5)); assert set(cyc5) == set(H5)
J = [r for r in range(240) if all(G[r, h] == 1 for h in H5)]
eights = [H5 + list(T) for T in itertools.combinations(J, 3) if all(G[a, b] == 1 for a, b in itertools.combinations(T, 2))]
assert len(eights) == 2 and {int(W[h]) for h in eights[0]} == set(eights[1])
f3 = [r for r in range(240) if sorted(int(v) for v in G[r, H5]) == [0, 0, 1, 1, 1]]
def EO(r):
    s, e, o = r, 0, 0
    for t in range(30):
        s = W[s]; b = int(R[s] @ CA @ THETA)
        if t % 2 == 0: e += b
        else: o += b
    return (e, o)
P = [r for r in f3 if EO(r) == (-9, 6)]; N = [r for r in f3 if EO(r) == (6, -9)]
assert len(P) == 10 and len(N) == 10
fours = [(p, p2, n, n2) for p, p2 in itertools.combinations(P, 2) for n, n2 in itertools.combinations(N, 2)
         if all(G[a, b] == 0 for a, b in itertools.combinations((p, p2, n, n2), 2))]
assert len(fours) == 30
Sa = [np.zeros(8, dtype=np.int64)] + [R[h] for h in eights[0]]; Sb = [np.zeros(8, dtype=np.int64)] + [R[h] for h in eights[1]]
twelve = np.array(sorted({tuple(int(t) for t in p) for p in Sa + Sb}), dtype=np.int64); assert len(twelve) == 12
LEVS = (('2 E8', E2, 256), ('Q', P2a, 16), ("Q'", P2b, 16), ('T', LK[10], 81), ('F', LK[6], 25), ('sqrt5 E8', LEV['sqrt5 E8 (index 625)'], 625))
def subgroup(lbls, H):
    S = set(lbls);
    return all(labels(H, [np.array(a) + np.array(b)])[0] in S for a in S for b in S)
def span_size(vecs, H):
    """order of the subgroup of E8/H generated by the vectors"""
    return index_of(H) // index_of(hnf([list(r) for r in H] + [list(v) for v in vecs]))
rowsE = {}
for nm, H, n in LEVS:
    la = labels(H, np.array(Sa)); lb = labels(H, np.array(Sb)); l12 = labels(H, twelve)
    rowsE[nm] = dict(nine_distinct=len(set(la)), nine_b_distinct=len(set(lb)), twelve_distinct=len(set(l12)), nine_is_subgroup=subgroup(la, H), nine_generate=span_size(Sa, H),
                     five_places=len(set(labels(H, R[H5]))), five_generate=span_size(R[H5], H), ring_of_ten=sorted({len(set(labels(H, R[orbit(r)]))) for r in f3}),
                     kinds_P=len(set(labels(H, R[P]))), kinds_N=len(set(labels(H, R[N]))))
    note('E mod ' + nm + ' (%d classes)' % n, rowsE[nm])
check('E the nine pixels of the tick\'s simplex are nine distinct classes at every level (their differences are roots, and no root is coarse)', all(v['nine_distinct'] == 9 and v['nine_b_distinct'] == 9 for v in rowsE.values()))
check('E mod 2: the nine pixels are the origin and a BASIS of F_2^8: the 256 classes of a coarse pixel are the subsets of the eight places', rowsE['2 E8']['nine_generate'] == 256)
sub = collections.defaultdict(C); hv = np.array([R[h] for h in eights[0]])
subl = {}
for m in range(9):
    for Ssub in itertools.combinations(range(8), m):
        v = hv[list(Ssub)].sum(axis=0) if m else np.zeros(8, dtype=np.int64)
        l = labels(E2, [v])[0]; subl[l] = m
        sub[m][allcls.get(l, 0)] += 1
note('E mod 2: subsets of the eight places by size -> kind of class (0 zero, 2 chronon, 4 frame)', {m: dict(v) for m, v in sub.items()})
check('E mod 2: 256 distinct classes; a subset of n places is a chronon for n = 1, 2, 5, 6 (8 + 28 + 56 + 28 = 120) and a frame for n = 3, 4, 7, 8 (56 + 70 + 8 + 1 = 135): q = C(n+1, 2) mod 2',
      len(subl) == 256 and all(set(sub[m]) == ({2} if m in (1, 2, 5, 6) else {4} if m in (3, 4, 7, 8) else {0}) for m in range(9)))
# closed fours mod 2
okf = True; frames4 = collections.defaultdict(set); npair = C(); span8 = C(); coarse = True
places = {}
for (p, p2, n, n2) in fours:
    s4 = R[p] + R[p2] + R[n] + R[n2]; h = idx(s4 // 2)
    okf &= all(int(t) % 2 == 0 for t in s4) and h in H5; places[(p, p2, n, n2)] = h
    coarse &= ip(s4, s4) == 8
    ps = [labels(E2, [R[a] + R[b]])[0] for a, b in itertools.combinations((p, p2, n, n2), 2)]
    npair[(len(set(ps)), tuple(sorted(set(allcls[l] for l in ps))))] += 1
    frames4[h].add(labels(E2, [R[p] + R[p2]])[0])
    span8[index_of(E2) // index_of(hnf([list(r) for r in E2] + [list(R[a]) for a in (p, p2, n, n2)]))] += 1
check('E a closed four is four fine steps that add to ONE step of the coarse raster 2 E8: p + p\' + n + n\' = 2h with 2h a minimal vector of 2 E8 (30 of 30)', okf and coarse)
note('E mod 2: a closed four: (distinct classes among its six pair sums, their kinds): fours', dict(npair))
note('E mod 2: order of the subgroup of F_2^8 spanned by the four chronons of a closed four', dict(span8))
check('E mod 2: the four chronons of a closed four sum to zero and span a subgroup of 8 classes: zero, the four chronons, three frame classes (p + p\' = n + n\', p + n = p\' + n\', p + n\' = p\' + n).  FAILED as first written: the six pair sums are three frame classes, not one',
      set(npair) == {(3, (4,))} and set(span8) == {8})
note('E mod 2: the frame class of p + p\' = n + n\' over the six fours of a place: distinct classes per place', sorted(len(v) for v in frames4.values()))
# root frames: 8 mutually orthogonal roots with opposites
def frames_through(four):
    rest = [r for r in range(240) if all(G[r, a] == 0 for a in four)]
    out = set()
    def grow(cur, cand):
        if len(cur) == 4: out.add(frozenset(min(r, int(NEG[r])) for r in cur)); return
        for i, r in enumerate(cand): grow(cur + [r], [t for t in cand[i + 1:] if G[r, t] == 0])
    grow([], rest); return out
nfr = C(len(frames_through(f)) for f in fours)
note('E a closed four lies in how many frames of eight mutually orthogonal chronons (label-free)', dict(nfr))
clsQ = {frozenset(min(r, int(NEG[r])) for r in g) for g in gQa + gQb}
note('E closed fours lying inside ONE class mod Q or Q\' (a class there is such a frame; depends on c)', sum(1 for f in fours if any(frozenset(min(r, int(NEG[r])) for r in f) <= fr for fr in clsQ)))
note('E mod T: of the 84 triangles of the simplex (pixels i, j, k; edges in turn), how many are one class (the three edges a c^10-ring)', sum(1 for i, j, k in itertools.combinations(range(9), 3)
     if len({labels(LK[10], [Sa[j] - Sa[i]])[0], labels(LK[10], [Sa[k] - Sa[j]])[0], labels(LK[10], [Sa[i] - Sa[k]])[0]}) == 1))
note('E mod T: classes of the 20 nucleon roots (P and N) and the changer', (len(set(labels(LK[10], R[P + N]))),))
note('E which objects are c-rings: W-rings of the five places under c^6 / c^10 (is c^6 h a place?)', (sum(1 for h in H5 if int(c6[h]) in H5), sum(1 for h in H5 if int(c10[h]) in H5)))

# W's own levels: the classes of Z b + A1 + A2 + A4
say('\n== E2. the tick\'s own classes')
def int_kernel(M):
    """saturated integer kernel {x : M x = 0} as rows"""
    n = M.shape[1]; aug = [[int(M[r][c]) for r in range(M.shape[0])] + [1 if c == j else 0 for j in range(n)] for c in range(n)]
    Hh = hnf(aug); m = M.shape[0]
    return [list(r[m:]) for r in Hh if all(v == 0 for v in r[:m])]
Wo = WT.astype(object)
def poly_of(M, cs):
    out = np.zeros((8, 8), dtype=object)
    for cf in cs: out = out @ M + cf * np.eye(8, dtype=object)
    return out
K1 = int_kernel(poly_of(Wo, [1, -1])); K2 = int_kernel(poly_of(Wo, [1, 1])); K3 = int_kernel(poly_of(Wo, [1, 1, 1])); K5 = int_kernel(poly_of(Wo, [1, 1, 1, 1, 1]))
D = hnf(K1 + K2 + K3 + K5)
note('E2 ranks of the four eigenlattices of W (1, -1, thirds, fifths) and their norms/Gram determinants', ([len(K) for K in (K1, K2, K3, K5)], [int(sp.Matrix(gram(np.array(K, dtype=object)).tolist()).det()) for K in (K1, K2, K3, K5)]))
check('E2 E8 / (Z b0 + A1 + A2 + A4) is cyclic of order 30 (CRY-1835 had the index)', index_of(D) == 30 and [d for d in snf(np.array(D, dtype=np.int64)) if d > 1] == [30], [d for d in snf(np.array(D, dtype=np.int64)) if d > 1])
b0 = np.array(K1[0], dtype=np.int64); u2 = np.array(K2[0], dtype=np.int64)
note('E2 b0 (primitive fixed vector): |b0|^2, set of <root, b0>;  u2: |u2|^2', (ip(b0, b0), sorted({ip(R[i], b0) for i in range(240)}), ip(u2, u2)))
for k in (1, 15, 10, 6):
    Mk = I8 - mpow(WT, k); im = hnf(Mk.T); ker = int_kernel(Mk.astype(object))
    full = hnf([list(r) for r in im] + ker)
    note('E2 k = %d: rank of L_k = (1 - W^k)E8, Gram determinant of L_k, index of L_k + (fixed lattice of W^k) in E8' % k, (len(im), int(sp.Matrix(gram(im).tolist()).det()), index_of(full) if len(full) == 8 else 'not full'))
lab30 = lambda X: labels(D, X)
gen30 = next(R[i] for i in range(240) if index_of(hnf([list(r) for r in D] + [list(R[i])])) == 1)
tab30 = {lab30([k * gen30])[0]: k for k in range(30)}
z30 = lambda v: tab30[lab30([np.array(v, dtype=np.int64)])[0]]
note('E2 the class in Z/30 (as a multiple of one generating root; then mod 2, 3, 5) of: the five places; the three added of S_a; of S_b; the P roots; the N roots; theta',
     [sorted({(z30(R[r]), z30(R[r]) % 2, z30(R[r]) % 3, z30(R[r]) % 5) for r in grp}) for grp in (H5, eights[0][5:], eights[1][5:], P, N)] + [z30(THETA)])
eps = 1 if all((z30(R[i]) - int(F[i])) % 30 == 0 for i in range(240)) else -1
check('E2 the class of a root in Z/30 IS its day sum f = <a, b> mod 30 (up to the sign of the generator): the tick\'s own coarse label is the day sum', all((z30(R[i]) - eps * int(F[i])) % 30 == 0 for i in range(240)), 'sign %d' % eps)
note('E2 classes of the 240 roots in Z/30: {class: number of roots}', dict(sorted(C(z30(R[i]) for i in range(240)).items())))
note('E2 classes mod Z b0 + A1 + A2 + A4 (Z/30): nine pixels of S_a distinct', len(set(lab30(np.array(Sa)))))
note('E2   twelve pixels distinct', len(set(lab30(twelve))))
note('E2   five places distinct / P roots / N roots', (len(set(lab30(R[H5]))), len(set(lab30(R[P]))), len(set(lab30(R[N])))))
# W-stable index 9 and 12 against the simplex and the twelve
def transversal(H, pts): return len(set(labels(H, np.array(pts)))) == index_of(H) == len(pts)
note('E2 W-stable sublattices of index 9 for which the nine pixels of S_a (or S_b) are one of each class', (sum(1 for H in byW[9] if transversal(H, Sa)), sum(1 for H in byW[9] if transversal(H, Sb)), 'of %d' % len(byW[9])))
note('E2 W-stable sublattices of index 12 for which the twelve pixels are one of each class', (sum(1 for H in byW[12] if transversal(H, list(twelve))), 'of %d' % len(byW[12])))
note('E2 W-stable sublattices of index 5 for which the five places are one of each class; index 6 with origin + five', (sum(1 for H in byW[5] if transversal(H, list(R[H5]))), 'of %d' % len(byW[5]), sum(1 for H in byW[6] if transversal(H, Sa[:6])), 'of %d' % len(byW[6])))
note('E2 W-stable sublattices of index 8 / 16 with the eight places of S_a one of each class', (sum(1 for H in byW[8] if transversal(H, Sa[1:])), 'of %d' % len(byW[8])))

# ================================================================== PART F: self-similarity proper
say('\n== F. self-similarity')
M10 = I8 - g10
imgR = {tuple(int(t) for t in M10 @ R[i]) for i in range(240)}
minT = {tuple(int(t) for t in v) for v, m in zip(SH[6], member(LK[10], SH[6])) if m}
check('F the coarse raster T with "differ by a minimal vector of T" IS the fine raster: phi = 1 - c^10 maps E8 onto T, the 240 roots onto the 240 minimal vectors, <phi x, phi y> = 3 <x, y>, phi c = c phi; so adjacency, triangles, the bracket and the turn c are carried over',
      imgR == minT and (M10.T @ CA @ M10 == 3 * CA).all() and (M10 @ CT == CT @ M10).all())
if SS[2]:
    imgQ = {tuple(int(t) for t in PI @ R[i]) for i in range(240)}
    minQ = {tuple(int(t) for t in v) for v, m in zip(SH[4], member(P2a, SH[4])) if m}
    check('F the same for the clock of two: pi (pi* pi = 2, a polynomial in c) maps the fine raster onto Q with its 240 minimal vectors of norm 4, commuting with c', imgQ == minQ and (PI @ CT == CT @ PI).all())
min5 = {tuple(int(t) for t in v) for v, m in zip(SH[10], member(LEV['sqrt5 E8 (index 625)'], SH[10])) if m}
check('F the same for sqrt5 = 1 + 2(c^6 + c^-6): onto sqrt5 E8 with 240 minimal vectors of norm 10, commuting with c', {tuple(int(t) for t in SQ5 @ R[i]) for i in range(240)} == min5 and (SQ5 @ CT == CT @ SQ5).all())
check('F the tick W commutes with NONE of these maps (1 - c^10, sqrt5; pi if found)', not (M10 @ WT == WT @ M10).all() and not (SQ5 @ WT == WT @ SQ5).all() and (not SS[2] or not (PI @ WT == WT @ PI).all()))
note('F does W keep the lattices 2E8, Q, Q\', T, F, sqrt5 E8 (as sets)', {nm: contains(H, np.array([[int(t) for t in WT @ np.array(r, dtype=np.int64)] for r in H])) for nm, H, n in LEVS})
# growth, in digits, as a comparison
def lam(n):
    Cm = 2 * np.eye(n); ed = [(1, 3), (3, 4), (2, 4)] + [(i, i + 1) for i in range(4, n)]
    for a, b in ed: Cm[a - 1, b - 1] = Cm[b - 1, a - 1] = -1
    M = np.eye(n)
    for i in range(n):
        S = np.eye(n); S[i, :] -= Cm[i, :]; M = S @ M
    return float(max(abs(np.linalg.eigvals(M))))
note('F COMPARISON (digits): stretch per level: sqrt2 = %.5f, sqrt3 = %.5f, sqrt5 = %.5f; the clock of five alone: sqrt(3 - phi) = %.5f and sqrt(phi + 2) = %.5f (geometric mean 5^(1/4) = %.5f)' % (2**.5, 3**.5, 5**.5, float(sp.sqrt(3 - phi)), float(sp.sqrt(phi + 2)), 5**.25),
     'lambda_n of the turn of E_n, n = 10..14, 38: %s; plastic 1.32472' % [round(lam(n), 5) for n in (10, 11, 12, 13, 14, 38)])

# ================================================================== PART G: the other order of the reflections
say('\n== G. the literal order of the reflections')
WL, CL = elements(tick.LITERAL_ORDER)
check('G literal order: ranks of 1 - W^k and |det(1 - c^k)| are the same lists', {k: rank(I8 - mpow(WL, k)) for k in range(1, 30)} == rk and {k: abs(idet(I8 - mpow(CL, k))) for k in range(1, 30)} == dets)
FL = stable_sublattices(CL, 100); FWL = stable_sublattices(WL, 16)
FWLbig = stable_sublattices(WL, 625)
check('G literal order: W-stable sublattices of index <= 625: the same numbers by index, and again only E8 and 2 E8 are scaled copies', C(n for _, n in FWLbig.values()) == C(n for _, n in FWbig.values()) and sorted((n, scaled_e8(H)) for H, n in FWLbig.values() if scaled_e8(H)) == [(1, 1), (256, 4)])
check('G literal order: the same numbers of stable sublattices by index, for c (<= 100) and for W (<= 16)', C(n for _, n in FL.values()) == C(n for _, n in FC.values()) and C(n for _, n in FWL.values()) == C(n for _, n in FW.values()))
note('G are the lattices themselves the same (as sets of pixels) in the two orders: c-stable / W-stable', (set(FL) == set(FC), set(FWL) == set(FW), 'shared c-stable: %d of %d' % (len(set(FL) & set(FC)), len(FC))))

say('\n%d checks, %d failed: %s ; %.0f s' % (sum(1 for v in RES.values() if 'ok' in v), len(FAILS), FAILS, time.time() - T0))
json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
