"""Run 2240 (B): every sl2 + sl2 subalgebra of E8, up to conjugacy, constructed; the 248 under each; hydrogen's levels.

E8 built from its roots (Frenkel-Kac signs, Jacobi checked). Everything is integral; linear algebra over F_p
(p = 2^31 - 1) with random elements, repeated with a second prime and seed.

1. The characteristics: a dominant h with labels c_i = alpha_i(h) in {0,1,2} is the h of an sl2-triple iff for a
   generic e in g_2(h) the equation [e, f] = h has a solution f in g_{-2}(h) (Jacobson-Morozov-Kostant). E8 has 70.
2. Pairs: S1 x S2 with characteristics (h1, h2). Take h1 dominant (one of the 69 nonzero). S2 lies in C(S1), inside
   the Levi L = g_0(h1), so up to W_L, h2 is L-dominant with L-labels in {0,1,2}, in the span of L's coroots.
   Joint grading g_{a,b}. By Kostant in g_0(h2) a generic e1 in g_{2,0} is conjugate (under C(h1) & C(h2)) to the e1 of
   any pair with these (h1, h2); solve [e1, f1] = h1 in g_{-2,0}; then by Kostant in C(S1) a generic e2 in
   g_{0,2} & C(e1) & C(f1) works iff any does; solve [e2, f2] = h2 with f2 in g_{0,-2} & C(e1) & C(f1).
   Necessary filters first (integrality, h2, h1 + h2, h1 - h2 among the 70 spectra, the 248 peels into (j1, j2)).
3. For each pair found: 248 = sum m(j1, j2) (j1, j2); hydrogen's level n is (j, j), j = (n - 1)/2.
Usage: e8_pairs.py [seed]   -> e8_pairs.json, prints a summary
"""
import sys, os, json, itertools, collections, time
from fractions import Fraction as Fr
import numpy as np
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 1
P = 2147483647 if SEED == 1 else 2147483629
rng = np.random.default_rng(SEED)

# ---------------------------------------------------------------- roots in Bourbaki's simple-root coordinates
h = Fr(1, 2)
simple = [[h, -h, -h, -h, -h, -h, -h, h]] + [[0] * 8 for _ in range(7)]
simple[1][0] = 1; simple[1][1] = 1
for i in range(2, 8):
    simple[i][i - 2] = -1; simple[i][i - 1] = 1
S = np.array([[float(x) for x in r] for r in simple])
roots_e = []
for i, j in itertools.combinations(range(8), 2):
    for si in (1, -1):
        for sj in (1, -1):
            v = [0.0] * 8; v[i] = si; v[j] = sj; roots_e.append(v)
for s in itertools.product((1, -1), repeat=8):
    if s.count(-1) % 2 == 0: roots_e.append([x / 2 for x in s])
roots_e = np.array(roots_e)
Cm = np.rint(S @ S.T).astype(int)                       # Cartan matrix
A = np.rint(np.linalg.solve(S.T, roots_e.T).T).astype(int)   # roots in simple coordinates
assert np.allclose(A @ S, roots_e) and len(A) == 240
Cinv = np.rint(np.linalg.inv(Cm)).astype(int)
assert np.array_equal(Cm @ Cinv, np.eye(8, dtype=int))
idx = {tuple(a): k for k, a in enumerate(A)}
B = np.triu(Cm, 1) + np.eye(8, dtype=int)
def eps(a, b): return -1 if (a @ B @ b) % 2 else 1
NEG = np.array([idx[tuple(-a)] for a in A])
# bracket table: BR[i][j] = (kind, target, coeff); kind 'r' root target, 'h' cartan vector (in H_i = alpha_i basis)
BR = {}
for i in range(240):
    for j in range(240):
        s = A[i] + A[j]
        if not s.any(): BR[(i, j)] = ('h', A[i], eps(A[i], A[j]))
        elif tuple(s) in idx: BR[(i, j)] = ('r', idx[tuple(s)], eps(A[i], A[j]))
# [H_k, E_a] = (alpha_k . a) E_a = (Cm @ a)_k
def jacobi_check(trials=3):
    """random x, y, z in the 248: [x,[y,z]] + cyclic = 0, over the integers"""
    def br(x, y):
        hx, rx = x; hy, ry = y
        hz = np.zeros(8, dtype=np.int64); rz = np.zeros(240, dtype=np.int64)
        wx = A @ Cm @ hx * 0  # placeholder
        # [H, E]: (alpha(H)) where alpha(H) = sum_k H_k (Cm a)_k = a . Cm . H
        ax = A @ (Cm @ hx); ay = A @ (Cm @ hy)
        rz += ax * ry - ay * rx
        nzx = np.nonzero(rx)[0]; nzy = np.nonzero(ry)[0]
        for i in nzx:
            for j in nzy:
                t = BR.get((i, j))
                if t is None: continue
                if t[0] == 'h': hz += rx[i] * ry[j] * t[2] * t[1]
                else: rz[t[1]] += rx[i] * ry[j] * t[2]
        return hz, rz
    def add(*vs):
        return sum(v[0] for v in vs), sum(v[1] for v in vs)
    for _ in range(trials):
        X = [(rng.integers(-3, 4, 8), rng.integers(-3, 4, 240)) for _ in range(3)]
        j = add(br(X[0], br(X[1], X[2])), br(X[1], br(X[2], X[0])), br(X[2], br(X[0], X[1])))
        assert not j[0].any() and not j[1].any(), "Jacobi fails"
    return True
print("Jacobi:", jacobi_check(), flush=True)

# ---------------------------------------------------------------- linear algebra mod P
def rref(M):
    M = M.copy() % P; r = 0; piv = []
    rows, cols = M.shape
    for c in range(cols):
        if r == rows: break
        nz = np.nonzero(M[r:, c])[0]
        if len(nz) == 0: continue
        k = r + nz[0]
        if k != r: M[[r, k]] = M[[k, r]]
        inv = pow(int(M[r, c]), P - 2, P)
        M[r] = (M[r] * inv) % P
        others = np.nonzero(M[:, c])[0]
        for o in others:
            if o != r: M[o] = (M[o] - M[o, c] * M[r]) % P
        piv.append(c); r += 1
    return M, piv

def solvable(M, b):
    """is M y = b solvable mod P"""
    if M.shape[1] == 0: return not (b % P).any()
    Aug = np.concatenate([M % P, (b % P)[:, None]], 1)
    nzr = np.nonzero(Aug.any(1))[0]
    Aug = Aug[nzr]
    _, piv = rref(Aug)
    return (M.shape[1] not in piv)

def nullspace(M):
    """basis (columns) of {y : M y = 0 mod P}"""
    n = M.shape[1]
    if n == 0: return np.zeros((0, 0), dtype=np.int64)
    nzr = np.nonzero((M % P).any(1))[0]
    if len(nzr) == 0: return np.eye(n, dtype=np.int64)
    R, piv = rref(M[nzr])
    free = [c for c in range(n) if c not in piv]
    N = np.zeros((n, len(free)), dtype=np.int64)
    for t, fcol in enumerate(free):
        N[fcol, t] = 1
        for r, pc in enumerate(piv): N[pc, t] = (-R[r, fcol]) % P
    return N

def inv_mod(fr):
    return (fr.numerator % P) * pow(fr.denominator % P, P - 2, P) % P

def ad_matrix(coef, Sx, Sy):
    """matrix of y -> [x, y], x = sum coef_k E_{Sx[k]}, y in span E_{Sy}; rows: 8 cartan + 240 roots"""
    M = np.zeros((248, len(Sy)), dtype=np.int64)
    for k, i in enumerate(Sx):
        ck = int(coef[k])
        if ck == 0: continue
        for col, j in enumerate(Sy):
            t = BR.get((i, j))
            if t is None: continue
            if t[0] == 'h': M[:8, col] = (M[:8, col] + ck * t[2] * t[1]) % P
            else: M[8 + t[1], col] = (M[8 + t[1], col] + ck * t[2]) % P
    return M

def target(xh):
    b = np.zeros(248, dtype=np.int64)
    for k in range(8): b[k] = inv_mod(Fr(xh[k]))
    return b

# ---------------------------------------------------------------- 1. the characteristics
def spectrum(vals):
    return tuple(sorted(collections.Counter(vals).items()))

def is_char(c):
    v = A @ c
    S2 = [i for i in range(240) if v[i] == 2]; Sm2 = [i for i in range(240) if v[i] == -2]
    if not S2: return False
    e = rng.integers(1, P, len(S2))
    M = ad_matrix(e, S2, Sm2)
    return solvable(M, target([Fr(int(x)) for x in Cinv @ c]))

t0 = time.time()
chars = []
for c in itertools.product((0, 1, 2), repeat=8):
    c = np.array(c)
    if not c.any(): continue
    v = A @ c
    n0 = 8 + int(np.sum(v == 0)); n2 = int(np.sum(v == 2))
    if n2 == 0 or n2 > n0: continue
    if is_char(c): chars.append(c)
print(f"characteristics found: {len(chars)} nonzero (+ 0) in {time.time()-t0:.0f}s", flush=True)
spec = {spectrum(list(A @ c) + [0] * 8): tuple(int(x) for x in c) for c in chars}
spec[spectrum([0] * 248)] = (0,) * 8
print("distinct spectra:", len(spec), flush=True)

def index_of(hvec_labels):
    """Dynkin index of an sl2 with labels d (alpha_i(h) = d_i): (h|h)/2, h = sum x_i alpha_i, x = Cinv d"""
    x = np.array([Fr(int(v)) if not isinstance(v, Fr) else v for v in (Cinv @ np.array(hvec_labels, dtype=object))])
    d = np.array(hvec_labels, dtype=object)
    return Fr(sum(x[i] * d[i] for i in range(8))) / 2   # (h|h) = x . Cm . x = x . d

# ---------------------------------------------------------------- 2. pairs
def peel2(vals1, vals2):
    cnt = collections.Counter(zip(vals1, vals2))
    out = collections.Counter()
    while cnt:
        top = max(cnt); n = cnt[top]
        if n < 0: return None
        a, b = top
        if a < 0 or b < 0: return None
        out[(a, b)] += n
        for s in range(a + 1):
            for t in range(b + 1):
                k = (a - 2 * s, b - 2 * t); cnt[k] -= n
                if cnt[k] < 0: return None
                if cnt[k] == 0: del cnt[k]
    return out

def construct(c1, d2):
    """does an sl2 x sl2 with labels c1 (h1) and d2 (h2) exist?"""
    v1 = A @ c1; v2 = A @ d2
    G = lambda a, b: [i for i in range(240) if v1[i] == a and v2[i] == b]
    S20, Sm20, S02, S0m2 = G(2, 0), G(-2, 0), G(0, 2), G(0, -2)
    if not S20 or not S02: return False
    e1 = rng.integers(1, P, len(S20))
    M1 = ad_matrix(e1, S20, Sm20)
    b1 = target([Fr(int(x)) for x in Cinv @ c1])
    # solve for f1 explicitly
    Aug = np.concatenate([M1, b1[:, None]], 1); nzr = np.nonzero(Aug.any(1))[0]
    R, piv = rref(Aug[nzr])
    if len(Sm20) in piv: return False
    f1 = np.zeros(len(Sm20), dtype=np.int64)
    for r, pc in enumerate(piv): f1[pc] = R[r, -1]
    # constraints on e2 in S02 and f2 in S0m2: commute with e1 and f1
    def comm_null(Sy):
        Ma = ad_matrix(e1, S20, Sy); Mb = ad_matrix(f1, Sm20, Sy)
        return nullspace(np.concatenate([Ma, Mb], 0))
    Ne = comm_null(S02); Nf = comm_null(S0m2)
    if Ne.shape[1] == 0 or Nf.shape[1] == 0: return False
    e2 = (Ne @ rng.integers(1, P, Ne.shape[1]).astype(object)) % P
    e2 = np.array([int(x) for x in e2], dtype=np.int64)
    M2 = ad_matrix(e2, S02, S0m2)
    M2f = np.array([[int(x) for x in row] for row in (M2.astype(object) @ Nf.astype(object)) % P], dtype=np.int64)
    x2 = [Fr(0)] * 8
    xs = solve_frac(Cm, d2)
    return solvable(M2f, target(xs))

def solve_frac(Cm, d):
    """x with Cm x = d, exact"""
    x = Cinv @ np.array([int(v) for v in d])
    return [Fr(int(v)) for v in x]

t0 = time.time()
found = {}
ntest = 0
for c1 in chars:
    Lset = [i for i in range(8) if c1[i] == 0]
    if not Lset: continue
    CL = Cm[np.ix_(Lset, Lset)].astype(float)
    CLinv = np.linalg.inv(CL)
    detL = round(abs(np.linalg.det(CL)))
    for cl in itertools.product((0, 1, 2), repeat=len(Lset)):
        if not any(cl): continue
        xL = CLinv @ np.array(cl, dtype=float)
        x2 = np.zeros(8); x2[Lset] = xL
        d2f = Cm @ x2
        d2 = np.rint(d2f).astype(int)
        if not np.allclose(d2f, d2, atol=1e-9): continue           # alpha(h2) integral on every root
        v1 = A @ c1; v2 = A @ d2
        if spectrum(list(v2) + [0] * 8) not in spec: continue
        if spectrum(list(v1 + v2) + [0] * 8) not in spec: continue
        if spectrum(list(v1 - v2) + [0] * 8) not in spec: continue
        pe = peel2(list(v1) + [0] * 8, list(v2) + [0] * 8)
        if pe is None: continue
        key = tuple(sorted(pe.items()))
        keysw = tuple(sorted(((b, a), m) for (a, b), m in pe.items()))
        canon = min(key, keysw)
        if canon in found: continue
        ntest += 1
        if construct(c1, d2):
            found[canon] = dict(h1=tuple(int(x) for x in c1), h2=tuple(int(x) for x in d2), dec=pe,
                                ind1=str(index_of(list(c1))), ind2=str(index_of(list(d2))))
print(f"pairs: {ntest} constructions tried, {len(found)} distinct 248 characters realised, {time.time()-t0:.0f}s",
      flush=True)

# ---------------------------------------------------------------- 3. hydrogen's levels in each
rows = []
for canon, f in found.items():
    dec = f['dec']
    lev = collections.Counter()
    for (a, b), m in dec.items():
        if a == b: lev[int(a) + 1] += int(m)          # (j, j), 2j = a, n = 2j + 1
    N = 0
    while lev.get(N + 1, 0) > 0: N += 1
    pure = all(a == b for (a, b) in dec)
    rows.append(dict(h1=f['h1'], h2=f['h2'], ind=(f['ind1'], f['ind2']),
                     dec=sorted([[int(a) / 2, int(b) / 2, int(m)] for (a, b), m in dec.items()], key=lambda t: (-t[0] - t[1], -t[0])),
                     levels=dict(sorted(lev.items())), N_all=N, n_max=max(lev) if lev else 0, pure=pure))
rows.sort(key=lambda r: (-r['N_all'], -r['n_max']))
json.dump(dict(n_chars=len(chars) + 1, n_pairs=len(rows), rows=rows), open(os.path.join(HERE, f"e8_pairs_s{SEED}.json"), "w"),
          indent=1, default=str)
dist = collections.Counter(r['N_all'] for r in rows)
print("distribution of N (levels 1..N all present):", dict(sorted(dist.items())))
print("largest single level per N_all:", {k: max(r['n_max'] for r in rows if r['N_all'] == k) for k in dist})
print("pure (j,j) only:", sum(r['pure'] for r in rows))
for r in rows[:12]:
    print(r['N_all'], r['n_max'], r['ind'], r['h1'], r['h2'], r['levels'])
    print("     ", " + ".join(f"{m}({a:g},{b:g})" for a, b, m in r['dec']))
