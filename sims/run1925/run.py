import os, re, itertools, math, json
from fractions import Fraction
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..'))
OUT = []
def p(*a):
    s = ' '.join(str(x) for x in a); print(s); OUT.append(s)

# ---------- 1. table
def rho(k):
    e = 0
    while k % 2 == 0: k //= 2; e += 1
    a, b = divmod(e, 4)
    return 8*a + 2**b
dq0 = [1,2,4,4,8,8,8,8]
def dq(q):
    return dq0[q % 8] * 16**(q // 8)
def maxq_modules(k):
    q = 0
    while k % dq(q+1) == 0: q += 1
    return q
p('== 1. table  (k, rho(k)-1 available, k-1 needed, verdict)')
for k in range(1, 25):
    av, nd = rho(k)-1, k-1
    p(f'k={k:2d} avail={av:2d} need={nd:2d} {"STEP" if av>=nd else "no"}')
bad = [k for k in range(1, 4097) if rho(k)-1 != maxq_modules(k)]
p('formula vs Clifford-module count for k<=4096, disagreements:', bad)
p('k<=4096 with a step:', [k for k in range(1,4097) if rho(k)-1 >= k-1])

# ---------- 2. signed permutations
def pairings(items):
    if not items: yield []; return
    a = items[0]
    for i in range(1, len(items)):
        b = items[i]
        rest = items[1:i] + items[i+1:]
        for r in pairings(rest): yield [(a, b)] + r
def skew_signed(k):
    if k % 2: return []
    res = []
    for pr in pairings(list(range(k))):
        for signs in itertools.product([1,-1], repeat=len(pr)):
            M = np.zeros((k,k), dtype=np.int64)
            for (i,j), s in zip(pr, signs):
                M[j,i] = s; M[i,j] = -s       # J e_i = s e_j, J e_j = -s e_i
            res.append(M)
    return res
def max_clique(mats):
    n = len(mats)
    adj = [0]*n
    for i in range(n):
        for j in range(i+1, n):
            if np.array_equal(mats[i]@mats[j], -(mats[j]@mats[i])):
                adj[i] |= 1<<j; adj[j] |= 1<<i
    best = [0, None]
    def rec(R, P, size):
        if size + bin(P).count('1') <= best[0]: return
        if P == 0:
            if size > best[0]: best[0] = size
            return
        while P:
            if size + bin(P).count('1') <= best[0]: return
            v = P.bit_length()-1
            rec(R|1<<v, P & adj[v], size+1)
            P &= ~(1<<v)
        if size > best[0]: best[0] = size
    # symmetry: WLOG fix nothing; plain exhaustive branch and bound
    rec(0, (1<<n)-1, 0)
    return best[0]
p('\n== 2. anticommuting signed permutations with square -1 (exhaustive)')
# also brute force all signed perms for k<=5 to confirm the skew characterisation
def all_sq_minus1(k):
    cnt = 0
    for perm in itertools.permutations(range(k)):
        for signs in itertools.product([1,-1], repeat=k):
            M = np.zeros((k,k), dtype=np.int64)
            for i in range(k): M[perm[i], i] = signs[i]
            if np.array_equal(M@M, -np.eye(k, dtype=np.int64)): cnt += 1
    return cnt
for k in range(1, 7):
    c = all_sq_minus1(k)
    p(f'k={k}: signed perms with J^2=-1 by brute force over all 2^k k! = {2**k*math.factorial(k)}: {c}; pairing count {len(skew_signed(k))}')
for k in range(2, 9):
    m = skew_signed(k)
    p(f'k={k}: singles={len(m)}  max mutually anticommuting set = {max_clique(m) if m else 0}   (rho-1 = {rho(k)-1})')

# odd k: det
p('odd k: det(J)^2 = det(J^2) = det(-1) = (-1)^k = -1 < 0, impossible over R (k=1,3,5,7 ...)')

# k=6 by quaternion module, and numerical antilinear search
def antilinear_min(m, trials=40, seed=0):
    # real 2m-dim, J = i. antilinear A = M conj; want A^2 = M conj(M) = -1
    from scipy.optimize import minimize
    rng = np.random.default_rng(seed)
    def f(x):
        M = (x[:m*m] + 1j*x[m*m:]).reshape(m, m)
        D = M @ M.conj() + np.eye(m)
        return float(np.sum(np.abs(D)**2))
    best = 1e9
    for _ in range(trials):
        r = minimize(f, rng.normal(size=2*m*m), method='BFGS', options={'gtol':1e-12})
        best = min(best, r.fun)
    return best
p('\n   antilinear A on C^m with A^2=-1 (A anticommutes with i): min |M conj(M)+1|^2 over 40 random starts')
for m in (1,2,3,4,5):
    p(f'   R^{2*m}: min = {antilinear_min(m):.3e}')
p('   R^6: complex structure J1 = diag of three [[0,-1],[1,0]] exists; a second anticommuting J2 would give J1 J2 with (J1J2)^2=-1, so R^6 a module over H, 4 | 6 false. Exact: det(M conj M)=|det M|^2>=0 but det(-1_3)=-1.')

# ---------- 3. explicit turns and the step
src = open(os.path.join(ROOT, 'Physics/SpaceTime/SpinNeedsADivisionAlgebra.lean')).read()
def lean_mats(name):
    i = src.index('def ' + name)
    j = src.index(']]', i) + 2
    blk = src[i:j]
    mats = []
    for mm in blk.split('!![')[1:]:
        rows = [r for r in mm.split(';')]
        M = []
        for r in rows:
            nums = re.findall(r'-?\d+', r.replace('(0 : ℤ)', '0'))
            if nums: M.append([int(x) for x in nums])
        mats.append(np.array(M, dtype=np.int64))
    return mats
Lc_ = lean_mats('complexLInt'); Lq_ = lean_mats('quatLInt'); Lo_ = lean_mats('octLInt')
p('\n== 3. explicit turns copied from SpinNeedsADivisionAlgebra.lean')
def check_set(Ls, name):
    n = Ls[0].shape[0]; I = np.eye(n, dtype=np.int64)
    ok_sq = all(np.array_equal(L@L, -I) for L in Ls)
    ok_an = all(np.array_equal(a@b, -(b@a)) for a, b in itertools.combinations(Ls, 2))
    ok_sk = all(np.array_equal(L.T, -L) for L in Ls)
    p(f'{name}: {len(Ls)} matrices on R^{n}: square -1 {ok_sq}, anticommute {ok_an}, skew {ok_sk}')
check_set(Lc_, 'complex'); check_set(Lq_, 'quaternion left mult'); check_set(Lo_, 'octonion left mult')
# non-closure of octonion products: L_a L_b is not +-L_c
nc = all(not any(np.array_equal(Lo_[a]@Lo_[b], s*Lo_[c]) for c in range(7) for s in (1,-1)) for a in range(7) for b in range(7) if a != b)
p('octonion: L_a L_b (a != b) is never +-L_c:', nc)
nq = all(any(np.array_equal(Lq_[a]@Lq_[b], s*Lq_[c]) for c in range(3) for s in (1,-1)) for a in range(3) for b in range(3) if a != b)
p('quaternion: L_a L_b is always +-L_c:', nq)

def F(L, c, s):
    n = L.shape[0]
    return c*np.eye(n, dtype=object) - s*L.astype(object)
def prod(ms, n):
    P = np.eye(n, dtype=object)
    for M in ms: P = P.dot(M)
    return P
def step(Ls, sigma, c, s):
    """V = Rev diag(A,B) S ; A = prod_{a in sigma} F_a, B = prod over reversed sigma; S = (1/m) J_{2m} - 1. Exact Fractions."""
    m = Ls[0].shape[0]
    A = prod([F(Ls[a], c[a], s[a]) for a in sigma], m)
    B = prod([F(Ls[a], c[a], s[a]) for a in reversed(sigma)], m)
    Z = np.zeros((m, m), dtype=object)
    D = np.block([[A, Z], [Z, B]])
    I = np.eye(m, dtype=object)
    Rev = np.block([[Z, I], [I, Z]])
    S = np.full((2*m, 2*m), Fraction(1, m), dtype=object) - np.eye(2*m, dtype=object)
    return Rev.dot(D).dot(S)
def is_orth_scaled(V, norm):
    n = V.shape[0]
    G = V.dot(V.T); H = V.T.dot(V)
    I = np.eye(n, dtype=object)
    return bool((G == norm*I).all() and (H == norm*I).all())
def tr(V): return sum(V[i,i] for i in range(V.shape[0]))
Fr = Fraction
def trial(Ls, k, c, s, orders, name):
    res = {}
    for sig in orders:
        V = step(Ls, list(sig), c, s)
        norm = 1
        for a in sig: norm *= (c[a]**2 + s[a]**2)
        res[tuple(sig)] = (tr(V), is_orth_scaled(V, norm))
    p(name, {''.join(map(str, kk)): (str(v[0]), v[1]) for kk, v in res.items()})
    return res
c3, s3 = Fr(3,5), Fr(4,5)
# k = 2
trial(Lc_, 2, [c3], [s3], [(0,)], 'k=2 step c=3/5 s=4/5, trace and orthogonal:')
# k = 4: all 6 orders of 3 turns, generic rational angles
cq = [Fr(3,5), Fr(5,13), Fr(8,17)]; sq = [Fr(4,5), Fr(12,13), Fr(15,17)]
r4 = trial(Lq_, 4, cq, sq, list(itertools.permutations(range(3))), 'k=4 all 6 orders (generic rational angles), trace, orthogonal:')
p('k=4: trace independent of order:', len({v[0] for v in r4.values()}) == 1, '; all orthogonal:', all(v[1] for v in r4.values()))
# k = 8: reproduce Lean numbers
c8 = [c3]*4 + [Fr(1)]*3; s8 = [s3]*4 + [Fr(0)]*3
ra = step(Lo_, [0,1,2,3,4,5,6], c8, s8); rb = step(Lo_, [3,1,2,0,4,5,6], c8, s8)
p('k=8 trace order 0123456:', tr(ra), ' order 3120456:', tr(rb), ' (Lean: -94/625, 418/625)')
p('k=8 orthogonal both:', is_orth_scaled(ra, 1), is_orth_scaled(rb, 1))
# k=8 all orders of the 4 moving directions, trace spread; and 3 moves independent
orders4 = [list(q)+[4,5,6] for q in itertools.permutations(range(4))]
tr4 = {}
for sg in orders4: tr4[tuple(sg[:4])] = tr(step(Lo_, sg, c8, s8))
p('k=8, 4 moves, 24 orders: distinct traces', sorted({str(v) for v in tr4.values()}))
c3m = [c3]*3 + [Fr(1)]*4; s3m = [s3]*3 + [Fr(0)]*4
t3 = {tuple(q): tr(step(Lo_, list(q)+[3,4,5,6], c3m, s3m)) for q in itertools.permutations(range(3))}
p('k=8, 3 moves on {0,1,2}, 6 orders: distinct traces', sorted({str(v) for v in t3.values()}))
# a 3-move set not a quaternion line? check all 3-subsets of 7 for order independence
dep3 = 0
for sub in itertools.combinations(range(7), 3):
    cc = [Fr(1)]*7; ss = [Fr(0)]*7
    for a in sub: cc[a] = c3; ss[a] = s3
    rest = [a for a in range(7) if a not in sub]
    vals = {tr(step(Lo_, list(q)+rest, cc, ss)) for q in itertools.permutations(sub)}
    dep3 += len(vals) > 1
p('k=8: 3-subsets of directions whose 6 orders give different traces:', dep3, 'of 35')

# ---------- 4. weaker steps
p('\n== 4. weaker steps: q turns on R^k, k=5,6,7 (floating point)')
def blockdiag(L, k):
    n = L.shape[0]
    M = np.zeros((k,k)); M[:n,:n] = L; return M
def numstep(Lts, ks, k, nu_phase=None):
    # A(k)=prod exp(-(k_a/2) L_a), L_a skew, squares -P; exp via cos/sin form on the support
    from scipy.linalg import expm
    A = np.eye(k)
    for L, ka in zip(Lts, ks): A = A @ expm(-(ka/2)*L)
    B = np.eye(k)
    for L, ka in zip(reversed(Lts), reversed(ks)): B = B @ expm(-(ka/2)*L)
    Z = np.zeros((k,k)); I = np.eye(k)
    D = np.block([[A, Z],[Z, B]]); Rev = np.block([[Z, I],[I, Z]])
    S = np.full((2*k,2*k), 1.0/k) - np.eye(2*k)
    return Rev @ D @ S
for k in (5, 6, 7):
    q = 3 if k >= 4 else 0
    if k == 6: q_list = [('3 turns on a 4-subspace (3+1 stage)', [blockdiag(np.array(L, float), k) for L in Lq_]),
                         ('1 turn on all of R^6 (1+1 stage)', [np.kron(np.eye(3), np.array(Lc_[0], float))])]
    else: q_list = [('3 turns on a 4-subspace (3+1 stage)', [blockdiag(np.array(L, float), k) for L in Lq_])]
    for name, Lts in q_list:
        nt = len(Lts)
        rng = np.random.default_rng(1)
        # orthogonality
        ks = rng.normal(size=nt)
        V = numstep(Lts, ks, k)
        orth = np.allclose(V@V.T, np.eye(2*k)) if False else None
        # small-momentum dispersion along each of the nt directions and along a random direction
        def bands(kk):
            ev = np.linalg.eigvals(numstep(Lts, kk, k)); ph = np.abs(np.angle(ev))
            d = np.minimum(ph, math.pi - ph)   # distance from the nearest of 0, pi (zero-momentum eigenvalues)
            return d
        scale = 1e-2
        out = []
        for d_ in range(nt):
            kk = np.zeros(nt); kk[d_] = scale
            d = bands(kk); mv = d[d > 1e-9]
            out.append((d_, int(len(mv)), round(float(mv.max())/scale, 4) if len(mv) else 0.0))
        sp = []
        for _ in range(5):
            u = rng.normal(size=nt); u /= np.linalg.norm(u)
            d = bands(scale*u); mv = d[d > 1e-9]
            sp.append((int(len(mv)), round(float(mv.max())/scale, 4) if len(mv) else 0.0))
        VV = numstep(Lts, ks, k)
        p(f'k={k} {name}: orthogonal {np.allclose(VV@VV.T, np.eye(2*k))}; per axis (axis, #moving of {2*k}, max speed): {out}; random directions (#moving, max speed) {sp}')
# CRY-673 comparison note
p('   (CRY-673: plain net on five links, speed 1/sqrt5 = %.4f; the numbers above are for the turned step, which at k=4 and 8 has speed 1/2: see Weyl square)' % (1/math.sqrt(5)))
# reference: speed at k=4 with 3 turns and k=8 with 7
for k, Ls in ((4, Lq_), (8, Lo_)):
    Lts = [np.array(L, float) for L in Ls]
    nt = len(Lts); u = np.random.default_rng(2).normal(size=nt); u /= np.linalg.norm(u)
    ev = np.linalg.eigvals(numstep(Lts, 1e-2*u, k)); ph = np.abs(np.angle(ev)); d = np.minimum(ph, math.pi-ph); mv = d[d>1e-9]
    p(f'reference k={k}, {nt} turns: moving {len(mv)} of {2*k}, speeds min/max {mv.min()/1e-2:.4f} {mv.max()/1e-2:.4f}')

# ---------- 5. counting
p('\n== 5. counting four-link and two-link stages')
for k in range(4, 9): p(f'k={k}: four-link stages C(k,4) = {math.comb(k,4)}, two-link stages C(k,2) = {math.comb(k,2)}')
fix = {0,1,2,3}
cnt = {}
for S in itertools.combinations(range(8), 4):
    sh = len(fix & set(S)); cnt[sh] = cnt.get(sh, 0)+1
p('k=8, 70 four-sets by links shared with a fixed one (shared: count):', dict(sorted(cnt.items(), reverse=True)))
p('formula C(4,j) C(4,4-j):', {j: math.comb(4,j)*math.comb(4,4-j) for j in (4,3,2,1,0)})
# Gram check of any four links of 1-J_8: determinant -3 (E12's form)
G = np.ones((8,8)) - 2*np.eye(8)*0   # placeholder replaced below
G = np.full((8,8), -1.0); np.fill_diagonal(G, 0.0)   # project's sign: null links, mutual product -1
sub = G[:4,:4]
p('Gram of any four links (null, mutual -1): det %.1f, signature eigenvalues %s' % (np.linalg.det(sub), np.round(np.linalg.eigvalsh(sub),3)))
for k in (4,5,6,7,8):
    Gk = np.full((k,k), -1.0); np.fill_diagonal(Gk, 0.0); ev = np.linalg.eigvalsh(Gk)
    p(f'k={k}: Gram eigenvalues {np.round(ev,3)}  (one negative, {k-1} positive: {k-1} space + 1 time)')
open(os.path.join(HERE, 'output.txt'), 'w').write('\n'.join(OUT)+'\n')
