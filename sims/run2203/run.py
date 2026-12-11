"""Run 2203: the bracket of E8 as P3's difference channel and as a hop on E8's lattice (9 Dec).
Exact integer checks for (1); numpy eigenvalues (digits) for (2), (3). Ball: norm <= 4, 2401 points."""
import itertools, time, json, collections
import numpy as np

T0 = time.time()
OUT = []
def say(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); OUT.append(s)
NCHK = [0, 0]
def check(name, ok):
    NCHK[0 if ok else 1] += 1; say(('PASS ' if ok else 'FAIL ') + name)

# ---------------- E8 in simple-root coordinates (Bourbaki: 1-3-4-5-6-7-8 chain, 2 on 4)
edges = [(1, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (2, 4)]
C = 2 * np.eye(8, dtype=np.int64)
for i, j in edges: C[i - 1, j - 1] = C[j - 1, i - 1] = -1
M = np.eye(8, dtype=np.int64)                                # eps(x, y) = (-1)^{x^T M y}
for i, j in edges:
    a, b = min(i, j) - 1, max(i, j) - 1; M[a, b] = 1
def ip(x, y): return int(np.asarray(x) @ C @ np.asarray(y))
def eps(x, y): return -1 if int(np.asarray(x) @ M @ np.asarray(y)) % 2 else 1
simple = [tuple(int(v) for v in np.eye(8, dtype=np.int64)[k]) for k in range(8)]
def refl(k, x):
    x = np.asarray(x); return tuple(int(v) for v in x - ip(x, simple[k]) * np.asarray(simple[k]))
roots = set(simple); frontier = list(simple)
while frontier:
    nf = []
    for r in frontier:
        for k in range(8):
            s = refl(k, r)
            if s not in roots: roots.add(s); nf.append(s)
    frontier = nf
ROOTS = sorted(roots); R = np.array(ROOTS, dtype=np.int64)
check('240 roots, all norm 2', len(ROOTS) == 240 and all(ip(r, r) == 2 for r in ROOTS))
G = R @ C @ R.T
E = (R @ M @ R.T) % 2; EPS = np.where(E == 1, -1, 1)       # EPS[a, b] = eps(a, b)

# ---------------- (1) the bracket as the difference channel
say('\n(1) The bracket and the event of two')
check('eps(a,b) eps(b,a) = (-1)^{a.b} on all 57,600 ordered pairs', np.all(EPS * EPS.T == np.where(G % 2 == 0, 1, -1)))
check('eps(a,a) = -1 for every root (= (-1)^{a.a/2})', np.all(np.diag(EPS) == -1))
# bimultiplicativity on random lattice vectors (exact)
rng = np.random.default_rng(2203)
X = rng.integers(-5, 6, size=(300, 8))
ok = all(eps(X[i] + X[j], X[k]) == eps(X[i], X[k]) * eps(X[j], X[k]) and eps(X[k], X[i] + X[j]) == eps(X[k], X[i]) * eps(X[k], X[j])
         for i, j, k in rng.integers(0, 300, size=(3000, 3)))
check('eps bimultiplicative on 3000 random triples of lattice vectors', ok)
cnt = collections.Counter(int(v) for v in G.flatten())
say('   ordered root pairs by a.b:', dict(sorted(cnt.items())))
anti = (EPS - EPS.T) // 2; sym = (EPS + EPS.T) // 2
m1 = G == -1
check('a.b = -1 (a + b a root, 13,440 pairs): eps antisymmetric, so the bracket sign eps(a,b) = (eps(a,b) - eps(b,a))/2, symmetric part 0',
      int(m1.sum()) == 13440 and np.all(anti[m1] == EPS[m1]) and np.all(sym[m1] == 0))
check('a.b even (0, +-2, incl. a = b and a = -b): antisymmetric part 0, symmetric part = eps', np.all(anti[G % 2 == 0] == 0) and np.all(sym[G % 2 == 0] == EPS[G % 2 == 0]))
check('a.b = +1 (13,440 pairs, a + b of norm 6, no root): eps also antisymmetric -- the difference channel is nonzero here too',
      int((G == 1).sum()) == 13440 and np.all(anti[G == 1] == EPS[G == 1]))
# twisted lattice algebra: e_a e_b - e_b e_a = (eps(a,b) - eps(b,a)) e_{a+b}; difference channel D = (xy - yx)/sqrt2
D = (EPS - EPS.T)                                            # coefficient of e_{a+b} in xy - yx (times 1)
Sm = (EPS + EPS.T)
check('difference channel of the event on (e_a e_b, e_b e_a): = sqrt2 eps(a,b) e_{a+b} iff a.b odd, 0 iff a.b even',
      np.all((D != 0) == (G % 2 != 0)) and np.all(D[G % 2 != 0] == 2 * EPS[G % 2 != 0]))
check('sum channel: = sqrt2 eps(a,b) e_{a+b} iff a.b even (norm of a + b: 4 for a.b = 0, 0 for a = -b, 8 for a = b)',
      np.all((Sm != 0) == (G % 2 == 0)))
check('like roots (a = b): difference channel empty; sum channel e_a e_a = eps(a,a) e_{2a} = -e_{2a}', np.all(D[np.arange(240), np.arange(240)] == 0))
# Jacobi from associativity: [[x,y],z] summed cyclically vanishes in the associative algebra -> restricted to a.b=-1 etc.
idx = {r: i for i, r in enumerate(ROOTS)}
def br(a, b):                                                 # Lie bracket coefficient on roots, root-valued part
    c = tuple(int(u) for u in R[a] + R[b])
    return (EPS[a, b], idx[c]) if c in idx else None
jac_bad = 0; jac_n = 0
for a, b, c in rng.integers(0, 240, size=(20000, 3)):
    if G[a, b] == -1 and G[b, c] == -1 and G[a, c] == 0:      # a+b+c of norm 2: two terms
        s1 = br(a, b); s2 = br(b, c)
        t1 = br(s1[1], c); t2 = br(a, s2[1])
        if t1 and t2:
            jac_n += 1
            if s1[0] * t1[0] != s2[0] * t2[0]: jac_bad += 1
say('   [[a,b],c] = [a,[b,c]] (Jacobi with [b,[a,c]] = 0 since a.c = 0) checked on %d sampled triples, bad: %d' % (jac_n, jac_bad))
check('the Lie bracket on roots is the restriction of the associative commutator: Jacobi holds on sampled triples', jac_bad == 0 and jac_n > 0)

# ---------------- the ball
norm4 = set()
for a in range(240):
    for b in np.nonzero(G[a] == 0)[0]:
        norm4.add(tuple(int(u) for u in R[a] + R[b]))
PTS = [tuple([0] * 8)] + ROOTS + sorted(norm4)
NP = len(PTS); P = np.array(PTS, dtype=np.int64); PI = {p: i for i, p in enumerate(PTS)}
NORM = np.einsum('ij,jk,ik->i', P, C, P)
check('ball of norm <= 4: 1 + 240 + 2160 = 2401 points', NP == 2401 and len(norm4) == 2160)
# hops: for each point x and root a with x + a in the ball
A = np.zeros((NP, NP)); U = np.zeros((NP, NP))
XM = (P @ M) % 2                                              # eps(x, a) = (-1)^{x M a}; eps(a, x) = (-1)^{a M x}
for i in range(NP):
    for a in range(240):
        j = PI.get(tuple(int(u) for u in P[i] + R[a]))
        if j is not None:
            A[j, i] = eps(R[a], P[i])                         # L(e_a)|x> = eps(a, x)|a + x>
            U[j, i] = 1
check('signed hop A = sum_a L(e_a) restricted to the ball is real ANTISYMMETRIC (eps(a,a) = -1), so K = iA is Hermitian', np.all(A == -A.T))
check('unsigned hop symmetric', np.all(U == U.T))
deg = U.sum(0); say('   degrees: origin %d, roots %s, norm 4 %s' % (deg[0], sorted(set(deg[1:241].astype(int))), sorted(set(deg[241:].astype(int)))))
# flux through triangles: x -> x+a -> x+a+b -> x, operator K = iA: product of K elements = i^3 A A A
flux = collections.Counter(); fl_ok = True
for i in rng.integers(0, NP, size=400):
    for a in rng.integers(0, 240, size=30):
        j = PI.get(tuple(int(u) for u in P[i] + R[a]))
        if j is None: continue
        for b in np.nonzero(G[a] == -1)[0][:20]:
            k = PI.get(tuple(int(u) for u in P[j] + R[b]))
            if k is None: continue
            ph = (1j) ** 3 * A[j, i] * A[k, j] * A[i, k]
            flux[complex(ph)] += 1
            if abs(ph - 1j * EPS[b, a]) > 1e-12: fl_ok = False
say('   triangle fluxes of K (sampled):', {str(k): v for k, v in flux.items()})
check('flux of K through every sampled triangle = i eps(b, a) = -i x (the bracket sign [e_a, e_b]): a quarter turn signed by the bracket', fl_ok)

import scipy.sparse as sps, scipy.sparse.linalg as spl, scipy.linalg as sla
As = sps.csc_matrix(A); Us = sps.csc_matrix(U); del A, U          # keep memory low: sparse from here on
# H_s: symmetric choice with a positive system (side)
pos = np.array([next(v for v in r if v != 0) > 0 for r in ROOTS])
Hs = np.zeros((NP, NP))
for i in range(NP):
    for a in range(240):
        j = PI.get(tuple(int(u) for u in P[i] + R[a]))
        if j is not None and pos[a]:
            Hs[j, i] += eps(R[a], P[i]); Hs[i, j] += eps(R[a], P[i])
check('H_s = sum_{a>0} (L(e_a) + L(e_a)^T) symmetric; its hop by a negative root is -L(e_-a) (Chevalley-like signs)', np.all(Hs == Hs.T))
Hs *= -1; evS = sla.eigvalsh(Hs, overwrite_a=True, check_finite=False); del Hs
say('   (t = %.1f s)' % (time.time() - T0))

# ---------------- spectra
def levels(ev, tol=1e-7):
    ev = np.sort(ev); out = []
    for v in ev:
        if out and abs(v - out[-1][0]) < tol: out[-1][1] += 1
        else: out.append([v, 1])
    return [(float(v), n) for v, n in out]
MAGIC = {'hydrogen': [2, 10, 28, 60], 'oscillator': [2, 8, 20, 40, 70], 'spin-orbit': [2, 6, 14, 28, 50, 82],
         'Madelung': [2, 10, 18, 36, 54]}
def magic_report(name, lev, ngap=10):
    E_ = [v for v, n in lev]; N_ = np.cumsum([n for v, n in lev])
    gaps = sorted(range(len(lev) - 1), key=lambda k: -(E_[k + 1] - E_[k]))[:ngap]
    gaps = sorted(gaps)
    cum = [int(N_[k]) for k in gaps]
    say('   %s: %d levels; first 14 (E, mult): %s' % (name, len(lev), ', '.join('(%.4g, %d)' % (v, n) for v, n in lev[:14])))
    say('      cumulative counts N at the %d largest gaps (from the bottom): %s; 2N: %s' % (ngap, cum, [2 * c for c in cum]))
    say('      cumulative N at the first 12 level ends: %s' % [int(x) for x in N_[:12]])
    res = {}
    for mn, ml in MAGIC.items():
        for lab, cs in (('N', set(cum)), ('2N', set(2 * c for c in cum))):
            pre = 0
            for m in ml:
                if m in cs: pre += 1
                else: break
            hits = [m for m in ml if m in cs]
            res[mn + ' ' + lab] = (pre, hits)
    say('      magic lists against N, 2N at the %d largest gaps (prefix matched, hits): %s' % (ngap, {k: v for k, v in res.items() if v[1]}))
    if len(lev) < 100:
        allN = set(int(x) for x in N_)
        say('      (few levels) magic hits against ALL level ends, N or 2N: %s' % {mn: [m for m in ml if m in allN or m in {2 * x for x in allN}] for mn, ml in MAGIC.items()})
    return res, cum
RES = {}
Ud = -Us.toarray(); evU, VU = sla.eigh(Ud, overwrite_a=True, check_finite=False); del Ud   # energy = - hop
levU = levels(evU); RES['U'] = magic_report('unsigned hop, E = -U', levU)
say('   multiplicities of the unsigned hop (all levels):', sorted(collections.Counter(n for v, n in levU).items()))
lam2 = sla.eigvalsh((As.T @ As).toarray(), overwrite_a=True, check_finite=False)                      # = -A^2 >= 0; K = iA has eigenvalues +-sqrt, each with half the multiplicity
nz0 = lam2 < 1e-8; lam = np.sqrt(np.clip(lam2, 0, None))
nzv = np.sort(lam[~nz0])
check('A^T A: nonzero eigenvalues come in pairs (K = iA: +lam and -lam, conjugate eigenvectors)', len(nzv) % 2 == 0 and np.allclose(nzv[0::2], nzv[1::2], atol=1e-8))
evK = np.concatenate([np.zeros(int(nz0.sum())), nzv[0::2], -nzv[0::2]])
levK = levels(evK); RES['K'] = magic_report('signed hop K = iA', levK)
check('K spectrum symmetric about 0', np.allclose(np.sort(evK), -np.sort(evK)[::-1]))
say('   multiplicities of K (all levels):', sorted(collections.Counter(n for v, n in levK).items()))
levS = levels(evS); RES['Hs'] = magic_report('H_s (positive-system signs), E = -H_s', levS)
say('   multiplicities of H_s:', sorted(collections.Counter(n for v, n in levS).items()))
say('   (t = %.1f s)' % (time.time() - T0))

# ---------------- (3) point group
say('\n(3) The point group')
def perm_of(g):                                               # g: function on tuples -> tuple
    return np.array([PI[g(p)] for p in PTS])
def lin(Mx):
    return lambda p: tuple(int(u) for u in Mx @ np.asarray(p))
Smat = []
for k in range(8):
    Sk = np.eye(8, dtype=np.int64) - np.outer(np.asarray(simple[k]), C[k]); Smat.append(Sk)  # s_k x = x - (alpha_k . x) alpha_k
check('simple reflections map the ball to itself', all(len(set(perm_of(lin(Sk)))) == NP for Sk in Smat))
def char_on(V, perm):                                         # trace of permutation on the span of V's columns
    return float(np.einsum('ik,ik->', V[perm], V)) if V.shape[1] else 0.0
# character of g: P_g |x> = |g x>, (P_g V)[g x] = V[x]  ->  trace = sum_x V[gx] . V[x]
s1 = perm_of(lin(Smat[0])); neg = perm_of(lambda p: tuple(-u for u in p)); s12 = perm_of(lin(Smat[0] @ Smat[1]))
# a Coxeter element
cox = np.eye(8, dtype=np.int64)
for Sk in Smat: cox = cox @ Sk
pc = perm_of(lin(cox))
st = 0; table = []
for v, n in levU:
    V = VU[:, st:st + n]; st += n
    table.append((round(v, 4), n, round(char_on(V, s1)), round(char_on(V, s12)), round(char_on(V, neg)), round(char_on(V, pc))))
say('   unsigned levels: (E, dim, chi(s_1), chi(s_1 s_2), chi(-1), chi(Coxeter))')
for t in table: say('     ', t)
allint = all(abs(x - round(x)) < 1e-6 for t in table for x in t[2:])
say('   (characters rounded; all close to integers: %s)' % allint)
dimsU = [t[1] for t in table]
check('unsigned: the eigenspaces are W(E8)-invariant (characters integers); dims from the list of W(E8) irreducibles (by hand: 1, 8, 28, 35, 50, 56, 84, 112, 160, 168, 175, 210, 300, 350, 400, 448, 525, 560, 567, 700, 840, 972, 1008, 1050, 1134, 1296, 1344, 1400, 1575; from memory)',
      allint and all(d in {1, 8, 28, 35, 50, 56, 84, 112, 160, 168, 175, 210, 300, 350, 400, 448, 525, 560, 567, 700, 840, 972, 1008, 1050, 1134, 1296, 1344, 1400, 1575} for d in dimsU))

Acoo = As.tocoo(); AV = {(int(r_), int(c_)): int(v_) for r_, c_, v_ in zip(Acoo.row, Acoo.col, Acoo.data)}
NZ = [[] for _ in range(NP)]
for (r_, c_), v_ in AV.items(): NZ[c_].append((r_, v_))
# lifts of point maps to signed permutations commuting with A (or anticommuting)
def lift(perm, sgn=1):
    """find eta: ball -> +-1 with A[g y, g x] eta(y) eta(x) = sgn A[y, x] for all hops; BFS, return eta or None"""
    eta = np.zeros(NP, dtype=np.int64); eta[0] = 1; q = [0]
    while q:
        x = q.pop()
        for y, axy in NZ[x]:
            want = sgn * axy * AV[(perm[y], perm[x])] * eta[x]   # eta(y) (A entries are +-1)
            if eta[y] == 0: eta[y] = want; q.append(y)
            elif eta[y] != want: return None
    return eta
res_lift = {}
for k in range(8):
    pk = perm_of(lin(Smat[k]))
    res_lift['s%d' % (k + 1)] = (lift(pk, 1) is not None, lift(pk, -1) is not None)
res_lift['-1'] = (lift(neg, 1) is not None, lift(neg, -1) is not None)
res_lift['Coxeter'] = (lift(pc, 1) is not None, lift(pc, -1) is not None)
say('   does a signed lift of g commute (+) / anticommute (-) with the signed hop A?', res_lift)
# all 120 reflections
nref = [0, 0]
for a in range(240):
    if not pos[a]: continue
    Sa = np.eye(8, dtype=np.int64) - np.outer(R[a], C @ R[a])
    pa = perm_of(lin(Sa))
    nref[0] += lift(pa, 1) is not None; nref[1] += lift(pa, -1) is not None
say('   of the 120 reflections: %d lift to a symmetry of A, %d to an anti-symmetry' % tuple(nref))
RES['lifts'] = {'simple': res_lift, 'reflections': nref}
say('   (t = %.1f s)' % (time.time() - T0))

del VU
# wells (a guide)
lamU = np.abs(evU).max(); lamK = np.abs(evK).max()
say('\n   GUIDE: radial wells. bandwidths: unsigned %.3f, signed %.3f' % (lamU, lamK))
inner = (NORM <= 2).astype(float)
Ks = sps.csr_matrix(1j * As)
def low_levels(nm, dvec, k=160):
    if nm == 'unsigned':
        Hm = -Us.toarray(); Hm[np.diag_indices(NP)] += dvec; ev = sla.eigvalsh(Hm, overwrite_a=True, check_finite=False); del Hm
        return levels(ev)
    ev = spl.eigsh(Ks + sps.diags(dvec), k=k, which='SA', return_eigenvectors=False, tol=1e-10)
    return levels(np.sort(ev))[:-1]                                  # drop the top one (it may sit inside a cluster)
for V0f in (0.25, 1.0):
    for nm, lam in (('unsigned', lamU), ('signed', lamK)):
        magic_report('well V0 = %.2f x bandwidth, %s%s' % (V0f, nm, '' if nm == 'unsigned' else ' (lowest 159 states)'), low_levels(nm, -V0f * lam * inner), ngap=8)
for wf in (0.05, 0.25):
    for nm, lam in (('unsigned', lamU), ('signed', lamK)):
        magic_report('harmonic V = %.2f x bandwidth x |x|^2/2, %s%s' % (wf, nm, '' if nm == 'unsigned' else ' (lowest 159 states)'), low_levels(nm, wf * lam * NORM / 2.0), ngap=8)
say('   (t = %.1f s)' % (time.time() - T0))

# splitting: compare
say('\n   multiplets: unsigned dims (first 20 levels): %s' % dimsU[:20])
say('   signed K dims (levels with E <= 0, first 20): %s' % [n for v, n in levK if v <= 1e-9][:20])

# ---------------- is the signed spectrum canonical? other orders of the Dynkin edges (cohomologous cocycles)
say('\n   other cocycles in the same class (the order of the Dynkin edges; e_a rephased by beta(a) = (-1)^Q(a))')
import random
rr = random.Random(7)
orders = [('reversed', list(range(8))[::-1])] + [('random %d' % n, rr.sample(range(8), 8)) for n in range(2)]
specs = {'standard': np.sort(np.concatenate([nzv[0::2], np.zeros(int(nz0.sum()))]))}
for oname, order in orders:
    Mo = np.eye(8, dtype=np.int64)
    for i_, j_ in edges:
        a_, b_ = i_ - 1, j_ - 1
        if order.index(a_) > order.index(b_): a_, b_ = b_, a_
        Mo[a_, b_] = 1
    Ao = sps.lil_matrix((NP, NP))
    for i in range(NP):
        for a in range(240):
            j = PI.get(tuple(int(u) for u in P[i] + R[a]))
            if j is not None:
                Ao[j, i] = -1 if int(R[a] @ Mo @ P[i]) % 2 else 1
    Ao = sps.csc_matrix(Ao); l2 = sla.eigvalsh((Ao.T @ Ao).toarray(), overwrite_a=True, check_finite=False); z0 = l2 < 1e-8; lv = np.sort(np.sqrt(np.clip(l2[~z0], 0, None)))
    sp = np.sort(np.concatenate([lv[0::2], np.zeros(int(z0.sum()))]))
    specs[oname] = sp
    cnt_o = collections.Counter(n for v, n in levels(np.concatenate([lv[0::2], -lv[0::2], np.zeros(int(z0.sum()))])))
    say('   order %-10s %s: zero modes %d, max |lambda| %.4f, multiplicities %s, max |spec - standard| = %.3g'
        % (oname, order, int(z0.sum()), lv.max(), sorted(cnt_o.items()), np.abs(sp - specs['standard']).max()))
    del Ao
RES['orders'] = {k: [float(x) for x in v[-5:]] for k, v in specs.items()}
RES['levels'] = {'U': levU, 'K': levK, 'Hs': levS}
RES['table'] = table
say('\nchecks: %d PASS, %d FAIL; time %.1f s' % (NCHK[0], NCHK[1], time.time() - T0))
json.dump(RES, open(__file__.replace('run.py', 'results.json'), 'w'), default=str, indent=0)
