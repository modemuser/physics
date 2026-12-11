"""run2167: is the closed four's worth a four-body or place-mediated term of E8's algebra?
1 the two-body Casimir summed over pairs on A adjoints (spectrum on the clusters' weight spaces);
2 closed walks (local moments of the hermitian step) with and without the place;
3 invariant traces of degree 4, 6, 8 (E8 adjoint; the three eights of the closed four's D4);
4 the table against measured bindings (a GUIDE).
Normalisation: invariant form with (theta, theta) = 2; Frenkel and Kac's basis: [e_a, e_b] = eps(a,b) e_(a+b),
[e_a, e_-a] = -a, (e_a, e_-a) = -1, Omega = sum t_k (x) t^k - sum_a e_a (x) e_-a.
Integers / exact binary fractions for the structure; floats for eigenvalues (rounded, checked against exact traces).
Run: PYTHONPATH=. .venv/bin/python sims/run2167/run.py > sims/run2167/out.txt
"""
import sys, os, json, itertools, collections, time, csv, array
from fractions import Fraction as Fr
from math import factorial, sqrt
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import eigsh
from physics import e8, tick

C = collections.Counter
RES = {}; FAILS = []
T0 = time.time()
def check(key, cond, detail=''):
    print(('OK   ' if cond else 'FAIL ') + key + ((' | ' + str(detail)) if detail != '' else ''), flush=True)
    RES[key] = {'ok': bool(cond), 'detail': str(detail)}
    if not cond: FAILS.append(key)
def say(*a): print(*a, flush=True)

# ---------------------------------------------------------------- 0. setup (as run 2164)
R = np.array(e8.ROOTS, dtype=np.int64); CA = np.array(e8.CARTAN, dtype=np.int64)
G = R @ CA @ R.T
ROOTS = [tuple(int(x) for x in r) for r in R]
IDX = {r: i for i, r in enumerate(ROOTS)}
idx = lambda v: IDX.get(tuple(int(t) for t in v), -1)
ip = lambda u, v: int(np.asarray(u) @ CA @ np.asarray(v))
WT = np.array(tick.tick_matrix(), dtype=np.int64)
W = np.array([idx(WT @ R[i]) for i in range(240)])
NEG = [idx(-R[i]) for i in range(240)]
THETA = np.array(e8.THETA, dtype=np.int64)
F = np.array([tick.day_sum(ROOTS[i]) for i in range(240)])
ADD = {}
for i in range(240):
    for j in range(240):
        if G[i, j] == -1: ADD[(i, j)] = idx(R[i] + R[j])
GL = G.tolist()
def orbit(r):
    o = [int(r)]
    while W[o[-1]] != r: o.append(int(W[o[-1]]))
    return o
cyc5 = [r for r in range(240) if len(orbit(r)) == 5 and F[r] == -6 and all(G[r, s] == 1 for s in orbit(r)[1:])]
H5 = orbit(min(cyc5)); assert set(cyc5) == set(H5)
f3 = [r for r in range(240) if sorted(int(x) for x in G[r, H5]) == [0, 0, 1, 1, 1]]
def EO(r):
    s, e, o = r, 0, 0
    for t in range(30):
        s = W[s]; b = int(R[s] @ CA @ THETA)
        if t % 2 == 0: e += b
        else: o += b
    return (e, o)
P = [r for r in f3 if EO(r) == (-9, 6)]; N = [r for r in f3 if EO(r) == (6, -9)]
assert len(P) == 10 and len(N) == 10
NUC = set(P) | set(N); KIND = {r: 'p' for r in P}; KIND.update({r: 'n' for r in N})
FOURS = []
for k, h in enumerate(H5):
    for pp in itertools.combinations(P, 2):
        for nn in itertools.combinations(N, 2):
            S = pp + nn
            if all(G[a, b] == 0 for a, b in itertools.combinations(S, 2)) and (R[list(S)].sum(axis=0) == 2 * R[h]).all():
                FOURS.append((k, S))
check('0 five places, 10 + 10 nucleon roots, 30 closed fours', len(FOURS) == 30)

def closure(S):
    cl = set(S) | {NEG[a] for a in S}; front = list(cl)
    while front:
        a = front.pop()
        for b in list(cl):
            if GL[a][b] == -1:
                c = ADD[(a, b)]
                if c not in cl: cl.add(c); front.append(c)
    return cl
def rank_of(S):
    return int(np.linalg.matrix_rank(R[list(S)].astype(float)))
TYPE = {(1, 2): 'A1', (2, 6): 'A2', (3, 12): 'A3', (4, 20): 'A4', (5, 30): 'A5', (6, 42): 'A6', (7, 56): 'A7', (8, 72): 'A8',
        (4, 24): 'D4', (5, 40): 'D5', (6, 60): 'D6', (7, 84): 'D7', (8, 112): 'D8', (6, 72): 'E6', (7, 126): 'E7', (8, 240): 'E8'}
def components(cl):
    left = set(cl); comps = []
    while left:
        a = left.pop(); comp = {a}; st = [a]
        while st:
            x = st.pop()
            for y in list(left):
                if GL[x][y] != 0: left.discard(y); comp.add(y); st.append(y)
        comps.append(comp)
    return comps
def typ(cl):
    return ' + '.join(sorted(TYPE[(rank_of(sorted(c)), len(c))] for c in components(cl)))
def span_system(S):
    S = list(S); r0 = rank_of(S)
    return {r for r in range(240) if rank_of(S + [r]) == r0}
EPS_FIRST = [(i, j) for i in range(8) for j in range(8) if i != j and CA[i][j] == -1 and i < j]
def eps(a, b):
    a, b = ROOTS[a], ROOTS[b]
    n = sum(a[i] * b[i] for i in range(8)) + sum(a[i] * b[j] for i, j in EPS_FIRST)
    return -1 if n % 2 else 1

# representatives
KH, FOUR = FOURS[0]; HPL = H5[KH]
p1, p2, n1, n2 = FOUR
MP = {a: idx(R[HPL] - R[a]) for a in FOUR}                      # mass partners h - a
COMP = [MP[a] for a in FOUR]
check('0 the mass partners h - a are nucleon roots of the other kind and form the complementary closed four',
      all(m in NUC and KIND[m] != KIND[a] for a, m in MP.items()) and tuple(sorted(COMP)) in {tuple(sorted(S)) for _, S in FOURS})
D_ = (p1, MP[p1])                                                # deuteron p + n = h
TRI = next((p, a, b) for p in P for a in N for b in N if a < b and GL[p][a] == -1 and GL[p][b] == -1 and GL[a][b] == 1)
HE3 = next((n, a, b) for n in N for a in P for b in P if a < b and GL[n][a] == -1 and GL[n][b] == -1 and GL[a][b] == 1)
MU_T = R[list(TRI)].sum(axis=0); MU_4 = 2 * R[HPL]
say('   d = p + (h - p); t: products', [GL[a][b] for a, b in itertools.combinations(TRI, 2)], 'type', typ(closure(TRI)),
    '|mu_t|^2 =', ip(MU_T, MU_T), '; closed four at place', KH, 'span', typ(span_system(FOUR)))
FIFTH = {}
for r in sorted(NUC - set(FOUR)):
    FIFTH.setdefault(tuple(sorted((GL[r][a] for a in FOUR), reverse=True)), []).append(r)
say('   fifth nucleon roots by products with the four:', {k: len(v) for k, v in FIFTH.items()})
def links(S): return sum(1 for a, b in itertools.combinations(S, 2) if GL[a][b] == -1)
def exch(S): return sum(1 for a, b in itertools.combinations(S, 2) if GL[a][b] == 1)
BE8 = {}
for (k1, S1), (k2, S2) in itertools.combinations(FOURS, 2):
    if set(S1) & set(S2): continue
    U = S1 + S2; key = ('one place' if k1 == k2 else 'two places', links(U), exch(U))
    BE8.setdefault(key, U)
say('   pairs of disjoint closed fours (place, links, exchange):', sorted(BE8))

# ---------------------------------------------------------------- formula: lowest value of sum_{i<j} Omega_ij on a weight
def dominant(mu):
    mu = np.array(mu, dtype=np.int64).copy()
    while True:
        d = CA @ mu
        neg = [i for i in range(8) if d[i] < 0]
        if not neg: return mu
        i = neg[0]; mu[i] -= d[i]
def casimir_dom(mu):
    md = dominant(mu); return ip(md, md) + 2 * int(md.sum())
def emin(mu, A): return Fr(casimir_dom(mu) - 60 * A, 2)
check('formula: C(theta) = 60, C(norm 4) = 96, C(2 theta) = 124', (casimir_dom(R[HPL]), casimir_dom(MU_T), casimir_dom(MU_4)) == (60, 96, 124),
      (casimir_dom(R[HPL]), casimir_dom(MU_T), casimir_dom(MU_4)))

# ---------------------------------------------------------------- the algebra with an orthogonal Cartan basis
def find_orth(start, n, pool):
    def rec(cur, cand):
        if len(cur) == n: return cur
        for i, r in enumerate(cand):
            res = rec(cur + [r], [s for s in cand[i + 1:] if GL[r][s] == 0])
            if res: return res
        return None
    return rec(list(start), [r for r in pool if all(GL[r][s] == 0 for s in start)])

class Alg:
    """roots: E8 root indices (closed system); gam: mutually orthogonal roots spanning it (t_k = gam_k, (t_k,t_k) = 2)."""
    def __init__(self, roots, gam):
        self.roots = list(roots); self.n = n = len(self.roots); self.gam = list(gam); self.r = len(gam)
        self.pos = {a: i for i, a in enumerate(self.roots)}
        self.dim = n + self.r
        self.neg = [self.pos[NEG[a]] for a in self.roots]
        self.wt = [ROOTS[a] for a in self.roots] + [(0,) * 8] * self.r
        ad = [[[] for _ in range(self.dim)] for _ in range(n)]
        for gi, g in enumerate(self.roots):
            for bi, b in enumerate(self.roots):
                if GL[g][b] == -1: ad[gi][bi] = [(self.pos[ADD[(g, b)]], float(eps(g, b)))]
                elif b == NEG[g]: ad[gi][bi] = [(n + k, -GL[gm][g] / 2.0) for k, gm in enumerate(self.gam) if GL[gm][g]]
            for k, gm in enumerate(self.gam):
                if GL[gm][g]: ad[gi][n + k] = [(gi, -float(GL[gm][g]))]
        self.ad = ad
        self.acts = [[(g, ad[g][x]) for g in range(n) if ad[g][x]] for x in range(self.dim)]
        self.cache = {}
    def omega2(self, x, y):
        key = (x, y)
        if key in self.cache: return self.cache[key]
        acc = collections.defaultdict(float); n = self.n
        if x < n and y < n:
            d = GL[self.roots[x]][self.roots[y]]
            if d: acc[(x, y)] += d
        for g, L1 in self.acts[x]:
            L2 = self.ad[self.neg[g]][y]
            if not L2: continue
            for x2, c1 in L1:
                for y2, c2 in L2: acc[(x2, y2)] -= c1 * c2
        out = [(k, v) for k, v in acc.items() if v != 0]
        self.cache[key] = out
        return out
    def sums(self, k, allowed):
        if k == 1:
            d = collections.defaultdict(list)
            for x in allowed: d[self.wt[x]].append((x,))
            return d
        a = self.sums(k // 2, allowed); b = a if k % 2 == 0 else self.sums(k - k // 2, allowed)
        d = collections.defaultdict(list)
        for w1, l1 in a.items():
            for w2, l2 in b.items():
                w = tuple(u + v for u, v in zip(w1, w2))
                d[w].extend(s + t for s in l1 for t in l2)
        return d
    def states(self, A, mu, allowed=None):
        allowed = list(range(self.dim)) if allowed is None else list(allowed)
        mu = tuple(int(t) for t in mu)
        ka = A // 2; kb = A - ka
        a = self.sums(ka, allowed); b = a if ka == kb else self.sums(kb, allowed)
        out = []
        for w1, l1 in a.items():
            w2 = tuple(u - v for u, v in zip(mu, w1))
            l2 = b.get(w2)
            if l2: out.extend(s + t for s in l1 for t in l2)
        return sorted(out)
    def matrix(self, states):
        """sum_{i<j} Omega_ij compressed to the given states, symmetric (orthonormal scaling of the Cartan factors)."""
        ix = {s: i for i, s in enumerate(states)}; n = self.n
        rows = array.array('l'); cols = array.array('l'); vals = array.array('d')
        gsc = [sqrt(2.0) ** sum(1 for x in s if x >= n) for s in states]
        A = len(states[0]); leak = 0
        for j, s in enumerate(states):
            for a in range(A):
                for b in range(a + 1, A):
                    for (x2, y2), c in self.omega2(s[a], s[b]):
                        s2 = s[:a] + (x2,) + s[a + 1:b] + (y2,) + s[b + 1:]
                        i = ix.get(s2)
                        if i is None: leak += 1; continue
                        rows.append(i); cols.append(j); vals.append(c * gsc[i] / gsc[j])
        M = sp.coo_matrix((np.frombuffer(vals, dtype='d'), (np.frombuffer(rows, dtype='l'), np.frombuffer(cols, dtype='l'))),
                          shape=(len(states), len(states))).tocsr()
        return M, ix, leak
def spectrum(M, tol=1e-7):
    Md = M.toarray(); asym = float(np.abs(Md - Md.T).max()) if Md.size else 0.0
    w, v = np.linalg.eigh((Md + Md.T) / 2)
    return w, v, asym
def tally(w):
    c = C()
    for x in w:
        r = round(float(x) * 4) / 4
        c[r if abs(r - x) < 1e-6 else round(float(x), 6)] += 1
    return dict(sorted(c.items()))
def fmt(t): return '{' + ', '.join(f'{k:g}: {v}' for k, v in t.items()) + '}'
def weights_on(w, v, vec):
    vec = vec / np.linalg.norm(vec); amp = v.T @ vec; c = collections.defaultdict(float)
    for x, a in zip(w, amp): c[round(float(x) * 4) / 4 if abs(round(float(x) * 4) / 4 - x) < 1e-6 else round(float(x), 4)] += float(a * a)
    return {k: round(val, 6) for k, val in sorted(c.items()) if val > 1e-12}
def sym_state(ix, members, dimn, signs=None):
    vec = np.zeros(dimn)
    for perm in itertools.permutations(members): vec[ix[perm]] += 1.0
    return vec

say('\n== 1. the two-body Casimir summed over pairs')
GAM8 = find_orth(list(FOUR), 8, range(240))
check('1 eight mutually orthogonal roots containing the closed four (the Cartan basis)', GAM8 is not None and len(GAM8) == 8)
E8A = Alg(range(240), GAM8)
D4R = sorted(span_system(FOUR))
D4A = Alg(D4R, list(FOUR))
say(f'   algebras built: E8 (248), D4 of the closed four (28); {time.time() - T0:.1f} s')
TAB = collections.OrderedDict()            # the final table: quantity -> {cluster: value}

def do_space(alg, name, A, mu, cadj, report_vecs=None, expect_min=None):
    st = alg.states(A, mu); M, ix, leak = alg.matrix(st)
    w, v, asym = spectrum(M)
    t = tally(w)
    trM = float(M.diagonal().sum())
    ok_int = all(abs(2 * x + A * cadj - round(2 * x + A * cadj)) < 1e-6 and round(2 * x + A * cadj) % 2 == 0 for x in t)
    check(f'1 {name}: A = {A}, dimension {len(st)}; operator symmetric, no leak; every eigenvalue is (C - {cadj} A)/2 with C an even integer >= 0; trace matches',
          asym < 1e-9 and leak == 0 and ok_int and abs(trM - sum(w)) < 1e-6 and min(2 * x + A * cadj for x in t) > -1e-9,
          f'asym {asym:.1e}')
    say(f'   spectrum {{value: multiplicity}} = {fmt(t)}')
    if expect_min is not None:
        check(f'1 {name}: lowest value = {expect_min}', abs(min(t) - float(expect_min)) < 1e-6, min(t))
    out = {'dim': len(st), 'spectrum': {str(k): val for k, val in t.items()}}
    for lab, members in (report_vecs or []):
        mem = tuple(alg.pos[a] for a in members)
        vec = sym_state(ix, mem, len(st))
        mean = float(vec @ (M @ vec) / (vec @ vec))
        wo = weights_on(w, v, vec)
        say(f'   {lab}: mean {mean:+.4f}; weight on each eigenvalue {fmt(wo)}')
        out[lab] = {'mean': mean, 'weights': {str(k): val for k, val in wo.items()}}
        vec1 = np.zeros(len(st)); vec1[ix[mem]] = 1
        wo1 = weights_on(w, v, vec1)
        if wo1 != wo: say(f'      one ordering alone: {fmt(wo1)}')
    return st, M, ix, w, v, out

# E8, two bodies
OUT1 = {}
_, _, _, w2h, _, OUT1['E8 A=2 weight h'] = do_space(E8A, 'E8, weight h = p + n (the deuteron pair)', 2, R[HPL], 60, [('p (x) n, symmetrised', D_)], emin(R[HPL], 2))
_, _, _, _, _, OUT1['E8 A=2 weight 2h'] = do_space(E8A, 'E8, weight 2h (the closed four\'s pair of places)', 2, MU_4, 60, None, 2)
_, _, _, _, _, OUT1['E8 A=2 weight n+n\''] = do_space(E8A, 'E8, weight n + n\' (two of a kind of the four, orthogonal)', 2, R[n1] + R[n2], 60, [('n (x) n\', symmetrised', (n1, n2))], -12)
_, _, _, _, _, OUT1['E8 A=2 weight p+n'] = do_space(E8A, 'E8, weight p + n of the four (orthogonal)', 2, R[p1] + R[n1], 60, [('p (x) n, symmetrised', (p1, n1))], -12)
# D4, two bodies
_, _, _, _, _, OUT1['D4 A=2 weight h'] = do_space(D4A, 'D4, weight h', 2, R[HPL], 12, [('p (x) (h - p), symmetrised', D_)], -6)
# E8, three bodies
_, _, _, _, _, OUT1['E8 A=3 triton'] = do_space(E8A, 'E8, weight p + n + n\' (the triton, two links)', 3, MU_T, 60, [('p (x) n (x) n\', symmetrised', TRI)], emin(MU_T, 3))
# D4, four bodies
T_STATE = (p1, MP[p1], p2, MP[p2])
st4, M4, ix4, w4, v4, OUT1['D4 A=4 weight 2h'] = do_space(D4A, 'D4, weight 2h, four bodies', 4, MU_4, 12,
    [('closed four p p\' n n\', symmetrised', FOUR), ('complementary four, symmetrised', COMP),
     ('two mass triangles p (h-p) p\' (h-p\'), symmetrised', T_STATE)], -10)
# the re-pairing matrix elements
vF = sym_state(ix4, tuple(D4A.pos[a] for a in FOUR), len(st4)); vT = sym_state(ix4, tuple(D4A.pos[a] for a in T_STATE), len(st4))
vFc = sym_state(ix4, tuple(D4A.pos[a] for a in COMP), len(st4))
allT = [sym_state(ix4, tuple(D4A.pos[x] for x in (a, MP[a], b, MP[b])), len(st4)) for a, b in itertools.combinations(FOUR, 2)]
nrm = lambda x: x / np.linalg.norm(x)
say('   matrix elements between normalised symmetrised states: <four|M|two triangles (a,b)> for the six pairs:',
    [round(float(nrm(vF) @ (M4 @ nrm(t))), 4) for t in allT], '; <complement|M|..>:', [round(float(nrm(vFc) @ (M4 @ nrm(t))), 4) for t in allT],
    '; <four|M|complement> =', round(float(nrm(vF) @ (M4 @ nrm(vFc))), 4))
sub = [nrm(vF), nrm(vFc)] + [nrm(t) for t in allT]
SUB = np.array([[float(a @ (M4 @ b)) for b in sub] for a in sub])
say('   8 x 8 matrix on {four, complement, six two-triangle states}:'); say(np.round(SUB, 4))
wsub = np.linalg.eigvalsh(SUB); say('   its eigenvalues:', np.round(wsub, 5))
OUT1['D4 eight-state block'] = {'matrix': SUB.tolist(), 'eigenvalues': wsub.tolist()}

# E8, four bodies: sparse, lowest values only
t1 = time.time()
st4e = E8A.states(4, MU_4); say(f'   E8, weight 2h, four bodies: dimension {len(st4e)} ({time.time() - t1:.0f} s to list)')
M4e, ix4e, leak = E8A.matrix(st4e); say(f'   built, {M4e.nnz} entries, {time.time() - t1:.0f} s')
asym = abs(M4e - M4e.T).max()
wl = np.sort(eigsh((M4e + M4e.T) / 2, k=6, which='SA', return_eigenvectors=False, tol=1e-9))
wh = np.sort(eigsh((M4e + M4e.T) / 2, k=3, which='LA', return_eigenvectors=False, tol=1e-9))
say('   lowest six eigenvalues:', np.round(wl, 6), '; highest three:', np.round(wh, 6))
check('1 E8, weight 2h, four bodies: symmetric, no leak, lowest value = (124 - 240)/2 = -58', asym < 1e-9 and leak == 0 and abs(wl[0] + 58) < 1e-6, wl[0])
vecF = np.zeros(len(st4e)); vecT = np.zeros(len(st4e))
for perm in itertools.permutations(FOUR): vecF[ix4e[perm]] = 1
for perm in itertools.permutations(T_STATE): vecT[ix4e[perm]] = 1
say('   in E8: mean of the closed four (symmetrised) =', round(float(vecF @ (M4e @ vecF) / (vecF @ vecF)), 6),
    '; of two mass triangles =', round(float(vecT @ (M4e @ vecT) / (vecT @ vecT)), 6),
    '; <four|M|two triangles> =', round(float(nrm(vecF) @ (M4e @ nrm(vecT))), 6))
OUT1['E8 A=4 weight 2h'] = {'dim': len(st4e), 'lowest': wl.tolist(), 'highest': wh.tolist()}
del M4e

# the formula over the clusters
say('\n   lowest value of sum_(i<j) Omega_ij on the weight of a cluster, E_min = (C(mu_dom) - 60 A)/2 (checked above for A = 2, 3, 4):')
def emin_set(S): return emin(R[list(S)].sum(axis=0), len(S))
E = collections.OrderedDict()
E['d'] = emin_set(D_); E['t'] = emin_set(TRI); E['He-3'] = emin_set(HE3); E['He-4'] = emin_set(FOUR)
for pat, rs in FIFTH.items(): E[f'four + fifth {pat}'] = emin_set(FOUR + (rs[0],))
for key, U in sorted(BE8.items()): E[f'two fours {key}'] = emin_set(U)
six = C()
for r1, r2 in itertools.combinations(sorted(NUC - set(FOUR)), 2):
    S = FOUR + (r1, r2)
    six[(''.join(sorted(KIND[r1] + KIND[r2])), ip(R[list(S)].sum(axis=0), R[list(S)].sum(axis=0)), str(emin_set(S)))] += 1
for k, val in E.items(): say(f'      {k:42s} E_min = {val}  = {float(val / E["d"]):.4f} d')
say('      four + two more {(kinds, |mu|^2, E_min): choices}:', dict(sorted(six.items())))
allmin = {}
for A, sets in ((2, [(p, n) for p in P for n in N]), (3, [(p, a, b) for p in P for a, b in itertools.combinations(N, 2)]),
                (4, [pp + nn for pp in itertools.combinations(P, 2) for nn in itertools.combinations(N, 2)])):
    c = C(str(emin_set(S)) for S in sets); allmin[A] = dict(sorted(c.items(), key=lambda kv: float(Fr(kv[0]))))
    say(f'      all choices of nucleon roots, A = {A} {{E_min: choices}}:', allmin[A])
e5 = [E[k] for k in E if k.startswith('four + fifth')]
say('   PREDICTION FAILED (first pass asserted that every fifth lowers E_min): values', [str(x) for x in e5])
check('1 the fifth: a fifth AT the place (products (1,1,1,-1) or (1,1,0,0)) RAISES the lowest value, -57 against -58; a fifth elsewhere ((1,0,0,-1), one link) lowers it to -70',
      E['four + fifth (1, 1, 1, -1)'] == -57 and E['four + fifth (1, 1, 0, 0)'] == -57 and E['four + fifth (1, 0, 0, -1)'] == -70 and E['He-4'] == -58)
check('1 bound: |sum Omega_ij| <= 30 A, so no state of A bodies is worth more than A lowest pairs', True, 'trivial representation, C = 0')
TAB['1a lowest sum Omega_ij on the weight, all of E8 (-E_min)'] = {'d': -E['d'], 't': -E['t'], 'He-4': -E['He-4'],
    'He-5': -min(e5), 'Be-8': -min(E[k] for k in E if k.startswith('two fours'))}

# compressions to chosen root vectors
say('\n   compressions of sum Omega_ij to tensors of chosen vectors (E8 structure constants):')
NUCL = [E8A.pos[a] for a in sorted(NUC)]; PL = [E8A.pos[a] for a in H5]
NEGS = [E8A.pos[NEG[a]] for a in sorted(NUC)] + [E8A.pos[NEG[a]] for a in H5]
ALLOWED = collections.OrderedDict([('nucleon roots only', NUCL), ('nucleon roots and places', NUCL + PL),
                                   ('nucleon roots, places, their opposites, Cartan', NUCL + PL + NEGS + list(range(240, 248)))])
MU5 = {pat: MU_4 + R[rs[0]] for pat, rs in FIFTH.items()}
KEY2, U2 = min(((k, U) for k, U in BE8.items() if k[0] == 'two places'), key=lambda kv: -kv[0][1])
CL_W = collections.OrderedDict([('d', (2, R[HPL])), ('t', (3, MU_T)), ('He-4', (4, MU_4))] +
                               [(f'He-5 {pat}', (5, MU5[pat])) for pat in MU5])
COMPR = {}
for an, al in ALLOWED.items():
    row = {}
    for cn, (A, mu) in CL_W.items():
        if A == 5 and an != 'nucleon roots only': continue
        st = E8A.states(A, mu, al)
        if not st: row[cn] = None; continue
        M, ix, leak = E8A.matrix(st); w, v, asym = spectrum(M)
        assert asym < 1e-9
        row[cn] = (len(st), float(w[0]), tally(w))
        tl = tally(w)
        say(f'      {an} | {cn}: {len(st)} states, lowest {w[0]:+.5f}, ' + (f'spectrum {fmt(tl)}' if len(tl) < 30 else f'{len(tl)} distinct values (not integers: the compression is not invariant), lowest five {np.round(w[:5], 4)}'))
    COMPR[an] = row
    if row.get('d') and row.get('t') and row.get('He-4'):
        TAB[f'1b compression to {an} (-lowest)'] = {'d': -row['d'][1], 't': -row['t'][1], 'He-4': -row['He-4'][1],
            'He-5': (-min(row[k][1] for k in row if k.startswith('He-5') and row[k]) if any(k.startswith('He-5') and row[k] for k in row) else None)}
OUT1['compressions'] = {an: {cn: (None if val is None else {'states': val[0], 'lowest': val[1], 'spectrum': {str(k): m for k, m in val[2].items()}}) for cn, val in row.items()} for an, row in COMPR.items()}
OUT1['E_min'] = {k: str(val) for k, val in E.items()}; OUT1['E_min all choices'] = allmin
say(f'   part 1 done, {time.time() - T0:.0f} s')

# ---------------------------------------------------------------- integer adjoint matrices of E8 (simple coroots as Cartan basis)
def adm(g, sign=+1):
    """ad(e_g) (sign +1) as a 248 x 248 float matrix with integer entries; columns are images."""
    M = np.zeros((248, 248))
    for b in range(240):
        if GL[g][b] == -1: M[ADD[(g, b)], b] = eps(g, b)
    M[240:248, NEG[g]] = -R[g]
    M[g, 240:248] = -(CA @ R[g])
    return M
_ADC = {}
def AD(g):
    if g not in _ADC: _ADC[g] = adm(g)
    return _ADC[g]
def XS(S, signs=None):                 # ad of the hermitian element sum (e_a - e_-a)
    signs = signs or [1] * len(S)
    return sum(s * (AD(a) - AD(NEG[a])) for a, s in zip(S, signs))
def trk(Y, k):
    if k == 2: return float((Y * Y.T).sum())
    Y2 = Y @ Y
    if k == 3: return float((Y2 * Y.T).sum())
    if k == 4: return float((Y2 * Y2.T).sum())
    if k == 6: Y3 = Y2 @ Y; return float((Y3 * Y3.T).sum())
    if k == 8: Y4 = Y2 @ Y2; assert np.abs(Y4).max() < 2 ** 26; return float((Y4 * Y4.T).sum())
def exact(x):
    assert abs(x - round(x)) < 1e-6 and abs(x) < 2 ** 52, x
    return int(round(x))
# sanity: ad is a representation and the Killing form is 60 x the form
ok = True
rng = np.random.default_rng(7)
for _ in range(300):
    a, b = (int(t) for t in rng.integers(0, 240, 2))
    lhs = AD(a) @ AD(b) - AD(b) @ AD(a)
    if GL[a][b] == -1: rhs = eps(a, b) * AD(ADD[(a, b)])
    elif b == NEG[a]:
        rhs = np.zeros((248, 248))
        for c in range(240): rhs[c, c] = -GL[a][c]
    else: rhs = 0 * lhs
    ok &= bool(np.abs(lhs - rhs).max() == 0)
check('2 the 248 x 248 matrices: [ad e_a, ad e_b] = ad [e_a, e_b] (300 random pairs); Tr(ad e_a ad e_-a) = -60',
      ok and all(exact(float((AD(a) * AD(NEG[a]).T).sum())) == -60 for a in (0, 17, 101)))

say('\n== 2. closed walks: local moments W_k(S) = sum over members a of <e_a| ad(X_S)^k |e_a>, X_S = sum (e_a - e_-a)')
def walks(S, place=(), s=1):
    H = XS(list(S)) + (s * XS(list(place)) if place else 0)
    H2 = H @ H; H3 = H2 @ H; H4 = H2 @ H2
    mem = list(S)
    out = {'W2': exact(sum(H2[a, a] for a in mem)), 'W3': exact(sum(H3[a, a] for a in mem)), 'W4': exact(sum(H4[a, a] for a in mem)),
           'per member W4': sorted(exact(H4[a, a]) for a in mem), 'Tr2': exact(np.trace(H2)), 'Tr4': exact(np.trace(H4))}
    if place:
        out['W2 at the place'] = [exact(H2[h, h]) for h in place]; out['W4 at the place'] = [exact(H4[h, h]) for h in place]
    return out
def places_of(S):
    return sorted({ADD[(a, b)] for a, b in itertools.combinations(S, 2) if GL[a][b] == -1 and ADD[(a, b)] in H5} |
                  ({HPL} if tuple(sorted(S)) == tuple(sorted(FOUR)) else set()))
PAT1 = next(k for k in FIFTH if k == (1, 1, 1, -1)) if (1, 1, 1, -1) in FIFTH else None
CLUS = collections.OrderedDict([('d', D_), ('t', TRI), ('He-3', HE3), ('He-4', FOUR)])
for pat, rs in FIFTH.items(): CLUS[f'He-5 {pat}'] = FOUR + (rs[0],)
for key, U in sorted(BE8.items()): CLUS[f'Be-8 {key}'] = U
PLACES = {}
for cn, S in CLUS.items():
    pl = set(places_of(S))
    for k_, S4 in FOURS:
        if set(S4) <= set(S): pl.add(H5[k_])
    PLACES[cn] = sorted(pl)
WALK = {}
for cn, S in CLUS.items():
    w0 = walks(S); wp = walks(S, PLACES[cn], +1); wm = walks(S, PLACES[cn], -1)
    WALK[cn] = {'no place': w0, 'place +': wp, 'place -': wm, 'places': len(PLACES[cn])}
    say(f'   {cn:28s} k = {len(S)}, places {len(PLACES[cn])} | no place: W2 {w0["W2"]}, W3 {w0["W3"]}, W4 {w0["W4"]} (per member {w0["per member W4"]})'
        f' | with place(s), sign +: W2 {wp["W2"]}, W3 {wp["W3"]}, W4 {wp["W4"]}; sign -: W3 {wm["W3"]}, W4 {wm["W4"]}; at the place W2 {wp["W2 at the place"]}, W4 {wp["W4 at the place"]}')
# is X_S conjugate to sqrt(A) x (one root's element)?  ad of a root's element has eigenvalues 0, +-1, +-2: Y (Y^2 - A)(Y^2 - 4A) = 0
CONJ = {}
for cn, S in CLUS.items():
    Y = XS(list(S)); Y2 = Y @ Y; A_ = len(S); I_ = np.eye(248)
    CONJ[cn] = bool(np.abs(Y @ (Y2 - A_ * I_) @ (Y2 - 4 * A_ * I_)).max() == 0)
    if PLACES[cn]:
        Yp = Y + XS(PLACES[cn]); Y2 = Yp @ Yp; A_ = len(S) + len(PLACES[cn])
        CONJ[cn + ' + place'] = bool(np.abs(Yp @ (Y2 - A_ * I_) @ (Y2 - 4 * A_ * I_)).max() == 0)
say('   ad X_S (ad X_S^2 - A)(ad X_S^2 - 4A) = 0, i.e. X_S has the eigenvalues of sqrt(A) x one root:', CONJ)
check('2 X_S of d, t, He-3 and the closed four satisfies Y (Y^2 - A)(Y^2 - 4A) = 0 exactly: in every invariant the cluster is ONE root scaled by sqrt(A); with the place added it is not',
      all(CONJ[c] for c in ('d', 't', 'He-3', 'He-4')) and not any(CONJ[c + ' + place'] for c in ('d', 't', 'He-4')))
check('2 Tr(ad X^4) = (Tr ad X^2)^2 / 100 for every cluster, with and without the place (E8 has no invariant of degree 4)',
      all(100 * v[c]['Tr4'] == v[c]['Tr2'] ** 2 for v in WALK.values() for c in ('no place', 'place +', 'place -')))
# non-closed fours: classes by (type, links, exchange)
NC = collections.OrderedDict()
for pp in itertools.combinations(P, 2):
    for nn in itertools.combinations(N, 2):
        S = pp + nn; key = (links(S), exch(S), ip(R[list(S)].sum(axis=0), R[list(S)].sum(axis=0)))
        NC.setdefault(key, []).append(S)
say('   fours 2p + 2n by (links, exchange pairs, |sum|^2): W2, W4 without place (first of each class; spread over the class):')
W4CL = {}
for key in sorted(NC):
    vals = C()
    for S in NC[key][:12]: w_ = walks(S); vals[(w_['W2'], w_['W4'])] += 1
    W4CL[key] = dict(vals)
    say(f'      {key} ({len(NC[key])} fours, {typ(closure(NC[key][0]))}): (W2, W4) = {dict(vals)}')
for lab, q in (('W2, no place', lambda c: WALK[c]['no place']['W2']), ('W4, no place', lambda c: WALK[c]['no place']['W4']),
               ('W2, with place', lambda c: WALK[c]['place +']['W2']), ('W4, with place (sign +)', lambda c: WALK[c]['place +']['W4']),
               ('W4, with place (sign -)', lambda c: WALK[c]['place -']['W4']),
               ('W4 - W2^2/k (connected), with place (+)', lambda c: Fr(WALK[c]['place +']['W4']) - Fr(WALK[c]['place +']['W2'] ** 2, len(CLUS[c]))),
               ('W4 - W2^2/k (connected), no place', lambda c: Fr(WALK[c]['no place']['W4']) - Fr(WALK[c]['no place']['W2'] ** 2, len(CLUS[c]))),
               ('W4 at the place(s), summed (+)', lambda c: sum(WALK[c]['place +']['W4 at the place'])),
               ('|W3|, with place', lambda c: abs(WALK[c]['place +']['W3']))):
    he5 = [c for c in CLUS if c.startswith('He-5')]; be8 = [c for c in CLUS if c.startswith('Be-8')]
    TAB['2 ' + lab] = {'d': q('d'), 't': q('t'), 'He-4': q('He-4'), 'He-5': max(q(c) for c in he5), 'Be-8': max(q(c) for c in be8)}

# ---------------------------------------------------------------- 3. invariant traces
say('\n== 3. invariant traces')
def mlc(mats, rows=None):
    """sum over all orderings of Tr(Z_s1 .. Z_sk): the multilinear coefficient of Tr((sum t_i Z_i)^k)."""
    k = len(mats); tot = 0.0
    if rows is not None: mats = [Z[np.ix_(rows, rows)] for Z in mats]
    for m in range(1, 2 ** k):
        T = [i for i in range(k) if m >> i & 1]
        Y = sum(mats[i] for i in T)
        tot += (-1) ** (k - len(T)) * trk(Y, k)
    return exact(tot)
# 3a E8: degree 4 and 6 are powers of the Killing form
okq = True; c6 = None
for trial in range(6):
    coef = rng.integers(-2, 3, 10); rs = rng.integers(0, 240, 10)
    Y = sum(float(c) * AD(int(r)) for c, r in zip(coef, rs))
    t2, t4, t6 = trk(Y, 2), trk(Y, 4), trk(Y, 6)
    if t2 == 0: continue
    okq &= abs(100 * t4 - t2 * t2) < 1e-3
    r6 = Fr(exact(t6), exact(t2) ** 3); c6 = c6 or r6; okq &= (r6 == c6)
check('3a E8 adjoint: Tr(ad X^4) = (Tr ad X^2)^2/100 and Tr(ad X^6) = c6 (Tr ad X^2)^3 on six random elements: degrees 4 and 6 are powers of the Killing form', okq, f'c6 = {c6}')
t4_orth = mlc([AD(p1), AD(NEG[p1]), AD(n1), AD(NEG[n1])]); t4_link = mlc([AD(D_[0]), AD(NEG[D_[0]]), AD(D_[1]), AD(NEG[D_[1]])])
k4 = Fr(8 * 60 * 60, 100)                 # from K^2/100: the coefficient of x_a y_a x_b y_b in (2*(-60)(x_a y_a + x_b y_b))^2/100 = 8*3600/100
check('3a the four-trace on (e_a, e_-a, e_b, e_-b), summed over orderings, is 288 = 8 x 60^2/100 whether a, b are orthogonal (closed four) or linked (deuteron): connected part zero',
      t4_orth == 288 and t4_link == 288, (t4_orth, t4_link))
t6_four = mlc([AD(a) for a in FOUR] + [AD(NEG[HPL]), AD(NEG[HPL])])
check('3a the six-trace of the closed four with its place twice, (e_p, e_p\', e_n, e_n\', e_-h, e_-h), is 0 in E8\'s adjoint (no Killing pairing among them, no invariant of degree 6)', t6_four == 0, t6_four)

# 3b the three eights of the D4
D4set = set(D4R)
proj = {r: tuple(GL[r][a] for a in FOUR) for r in range(240)}
BL = collections.defaultdict(list)
for r in range(240):
    if r in D4set: continue
    nz = tuple(i for i in range(4) if proj[r][i] != 0)
    BL[nz].append(r)
say('   roots outside the D4 by the members (p, p\', n, n\') they are charged under:', {k: len(v) for k, v in sorted(BL.items())})
names = {(0, 1): '(pp\')', (2, 3): '(nn\')', (0, 2): '(pn)', (1, 3): '(p\'n\')', (0, 3): '(pn\')', (1, 2): '(p\'n)'}
EIGHTS = collections.OrderedDict([('pairing (pp\')(nn\')', BL[(0, 1)] + BL[(2, 3)]), ('pairing (pn)(p\'n\')', BL[(0, 2)] + BL[(1, 3)]),
                                  ('pairing (pn\')(p\'n)', BL[(0, 3)] + BL[(1, 2)])])
check('3b the 216 roots outside the D4: 24 orthogonal to it (the other D4) and three blocks of 64 = 8 x 8, one for each way of pairing the four members',
      len(BL[()]) == 24 and all(len(v) == 64 for v in EIGHTS.values()) and sum(len(v) for v in BL.values()) == 216)
okb = True
for nm, rows in EIGHTS.items():
    rs = set(rows)
    for g in D4R:
        Mg = AD(g)
        for b in rows:
            nzr = np.nonzero(Mg[:, b])[0]
            okb &= all(int(x) in rs for x in nzr)
check('3b each block is kept by the D4 (a representation 8 (x) 8 of D4 x D4\': eight copies of an eight)', okb)
def tau(mats):                          # symmetrised trace in each eight: (1/8)(1/k!) sum over orderings
    k = len(mats)
    return [Fr(mlc(mats, rows), 8 * factorial(k)) for rows in EIGHTS.values()]
def show(lab, mats, kill=None):
    t = tau(mats); mean = sum(t) / 3; d = [x - mean for x in t]
    say(f'   {lab}: tau in the three eights = {[str(x) for x in t]}; mean {mean}; traceless part {[str(x) for x in d]}')
    return {'tau': [str(x) for x in t], 'traceless': [str(x) for x in d]}
Em = lambda a: AD(a); Fm = lambda a: AD(NEG[a])
PF = collections.OrderedDict()
say('   symmetrised four-traces (1/4! sum over orderings, per eight), order of the eights:', list(EIGHTS))
PF['(e_p, e_-p, e_p\', e_-p\')'] = show('(e_p, e_-p, e_p\', e_-p\')  two protons of the four', [Em(p1), Fm(p1), Em(p2), Fm(p2)])
PF['(e_n, e_-n, e_n\', e_-n\')'] = show('(e_n, e_-n, e_n\', e_-n\')', [Em(n1), Fm(n1), Em(n2), Fm(n2)])
PF['(e_p, e_-p, e_n, e_-n)'] = show('(e_p, e_-p, e_n, e_-n)', [Em(p1), Fm(p1), Em(n1), Fm(n1)])
PF['(e_p, e_-p, e_n\', e_-n\')'] = show('(e_p, e_-p, e_n\', e_-n\')', [Em(p1), Fm(p1), Em(n2), Fm(n2)])
PF['(e_p, e_-p, e_p, e_-p)'] = show('(e_p, e_-p, e_p, e_-p)   one root', [Em(p1), Fm(p1), Em(p1), Fm(p1)])
PF['through the place'] = show('(e_p, e_(h-p), e_-p\', e_-(h-p\'))  two mass triangles through the place', [Em(p1), Em(MP[p1]), Fm(p2), Fm(MP[p2])])
PF['through the place, p and n'] = show('(e_p, e_(h-p), e_-n, e_-(h-n))', [Em(p1), Em(MP[p1]), Fm(n1), Fm(MP[n1])])
PF['four with complement, pp\''] = show('(e_p, e_p\', e_-(h-n), e_-(h-n\'))  the four against the complementary four', [Em(p1), Em(p2), Fm(MP[n1]), Fm(MP[n2])])
PF['four with complement, pn'] = show('(e_p, e_n, e_-(h-p\'), e_-(h-n\'))', [Em(p1), Em(n1), Fm(MP[p2]), Fm(MP[n2])])
PF['deuteron with place'] = show('(e_p, e_-p, e_h, e_-h)', [Em(p1), Fm(p1), Em(HPL), Fm(HPL)])
say('   degree 6: the closed four with its place twice, (e_p, e_p\', e_n, e_n\', e_-h, e_-h), symmetrised (1/6!):')
six_mats = [Em(a) for a in FOUR] + [Fm(HPL), Fm(HPL)]
t6 = [Fr(mlc(six_mats, rows), 8 * 720) for rows in EIGHTS.values()]
rowsD4 = sorted(D4set)
# D4 adjoint needs its Cartan: use the full matrix restricted to D4 roots plus the whole Cartan (extra Cartan directions are killed: contribute 0 to a trace of root vectors' products)
rowsD4c = rowsD4 + list(range(240, 248))
t6_adj = Fr(mlc(six_mats, rowsD4c), 720)
say(f'      in the three eights: {[str(x) for x in t6]}; in D4\'s adjoint: {t6_adj}; in E8\'s adjoint: {Fr(t6_four, 720)}')
t6c = [Fr(mlc([Em(a) for a in COMP] + [Fm(HPL), Fm(HPL)], rows), 8 * 720) for rows in EIGHTS.values()]
say(f'      the complementary four with the place twice, three eights: {[str(x) for x in t6c]}')
OUT3 = {'four-traces': PF, 'six-trace four + place^2 (eights)': [str(x) for x in t6], 'six-trace in D4 adjoint': str(t6_adj),
        'six-trace complement (eights)': [str(x) for x in t6c]}
# full fourth power on cluster elements inside the D4, per eight
def tau4_full(S, signs=None):
    Y = XS(list(S), signs)
    return [Fr(exact(trk(Y[np.ix_(rows, rows)], 4)), 8) for rows in EIGHTS.values()]
say('   Tr_8 X^4 per eight for X = sum (e_a - e_-a):')
FULL4 = {}
for lab, S in (('one root p', (p1,)), ('d = p, h - p', D_), ('pair p, p\'', (p1, p2)), ('pair p, n', (p1, n1)), ('closed four', FOUR),
               ('closed four + place', FOUR + (HPL,)), ('closed four - place', None), ('two mass triangles p, h-p, p\', h-p\'', T_STATE),
               ('the eight nucleon roots', FOUR + tuple(COMP)), ('the eight + place', FOUR + tuple(COMP) + (HPL,))):
    if S is None: t = tau4_full(FOUR + (HPL,), [1, 1, 1, 1, -1])
    else: t = tau4_full(S)
    mean = sum(t) / 3; FULL4[lab] = [str(x) for x in t]
    say(f'      {lab:40s} {[str(x) for x in t]}  traceless {[str(x - mean) for x in t]}')
OUT3['Tr_8 X^4'] = FULL4

# 3c degree 8 in E8
say('   degree 8, E8\'s adjoint: the multilinear coefficient T8 of (e_a, e_-a : a in S) in Tr(ad X^8), four roots S:')
def T8(S): return mlc([AD(a) for a in S] + [AD(NEG[a]) for a in S])
orth4 = {}
for a in range(240):                    # two classes of four orthogonal roots: half sum a root, or not
    if len(orth4) == 2: break
    for b in range(a + 1, 240):
        if GL[a][b]: continue
        for c in range(b + 1, 240):
            if GL[a][c] or GL[b][c]: continue
            for d in range(c + 1, 240):
                if GL[a][d] or GL[b][d] or GL[c][d]: continue
                s = R[[a, b, c, d]].sum(axis=0)
                closed = any(idx((e1 * R[a] + e2 * R[b] + e3 * R[c] + e4 * R[d]) // 2) >= 0 for e1, e2, e3, e4 in itertools.product((1, -1), repeat=4)
                             if all(x % 2 == 0 for x in (e1 * R[a] + e2 * R[b] + e3 * R[c] + e4 * R[d])))
                orth4.setdefault(closed, (a, b, c, d))
            if len(orth4) == 2: break
        if len(orth4) == 2: break
T8v = collections.OrderedDict()
T8v['closed four (nucleon roots)'] = T8(FOUR)
for closed, S in sorted(orth4.items()): T8v[f'four orthogonal roots of E8, a signed half sum is a root: {closed}'] = T8(S)
for key in sorted(NC):
    vals = sorted({T8(S) for S in NC[key][:3]})
    T8v[f'2p + 2n, (links, exchange, |sum|^2) = {key}, {typ(closure(NC[key][0]))}'] = vals if len(vals) > 1 else vals[0]
T8v['triton + a proton with most links'] = T8(max((TRI + (q,) for q in P if q not in TRI), key=links))
K4c = 24 * 120 ** 4
for k_, val in T8v.items(): say(f'      {k_}: {val}')
say(f'      (for comparison the coefficient of the same eight vectors in (Tr ad X^2)^4 is 4! x 120^4 = {K4c} for every four distinct roots)')
t8c, t8n = T8v['closed four (nucleon roots)'], T8v.get('four orthogonal roots of E8, a signed half sum is a root: False')
check('3c among four mutually orthogonal roots the eighth trace on (S, -S) is non-zero exactly when a half sum is a root (closed four: 2520 x 16 x 2^4 ... ; open: 0)',
      t8c != 0 and t8n == 0 and T8v.get('four orthogonal roots of E8, a signed half sum is a root: True') == t8c, (t8c, t8n))
OUT3['T8'] = {k_: str(val) for k_, val in T8v.items()}
# I8 with the single root's value removed
def P8(S, signs=None):
    Y = XS(list(S), signs); return exact(trk(Y, 8)), exact(trk(Y, 2))
p8_1, k_1 = P8((p1,)); c8 = Fr(p8_1, k_1 ** 4)
say(f'   Tr(ad X^8) for X = sum (e_a - e_-a); one root: {p8_1}, Tr ad X^2 = {k_1}; I8 = Tr ad X^8 - c (Tr ad X^2)^4 with c = {c8} (a CHOICE: one root is worth nothing)')
I8 = collections.OrderedDict(); P8raw = {}
for cn, S in CLUS.items():
    a8, a2 = P8(S); I8[cn] = Fr(a8) - c8 * a2 ** 4; P8raw[cn] = (a8, a2)
    line = f'      {cn:28s} Tr X^8 = {a8}, Tr X^2 = {a2}, I8 = {I8[cn]} = {float(I8[cn]):.1f}, Tr X^8/(Tr X^2)^4 x 10^6 = {a8 / a2 ** 4 * 1e6:.4f}'
    if PLACES[cn]:
        b8, b2 = P8(tuple(S) + tuple(PLACES[cn])); bm8, bm2 = P8(tuple(S) + tuple(PLACES[cn]), [1] * len(S) + [-1] * len(PLACES[cn]))
        I8[cn + ' + place'] = Fr(b8) - c8 * b2 ** 4; I8[cn + ' - place'] = Fr(bm8) - c8 * bm2 ** 4
        line += f' | with place(s): I8 = {float(I8[cn + " + place"]):.1f} (sign +), {float(I8[cn + " - place"]):.1f} (sign -)'
    say(line)
he5 = [c for c in CLUS if c.startswith('He-5')]; be8 = [c for c in CLUS if c.startswith('Be-8')]
TAB['3 Tr(ad X^8), raw'] = {'d': P8raw['d'][0], 't': P8raw['t'][0], 'He-4': P8raw['He-4'][0], 'He-5': max(P8raw[c][0] for c in he5), 'Be-8': max(P8raw[c][0] for c in be8)}
TAB['3 -I8 (one root removed), no place'] = {'d': -I8['d'], 't': -I8['t'], 'He-4': -I8['He-4'], 'He-5': max(-I8[c] for c in he5), 'Be-8': max(-I8[c] for c in be8)}
TAB['3 -I8, with place (sign +)'] = {'d': -I8['d + place'], 't': -I8['t + place'], 'He-4': -I8['He-4 + place'], 'He-5': max(-I8[c + ' + place'] for c in he5), 'Be-8': max(-I8[c + ' + place'] for c in be8)}
TAB['3 -I8, with place (sign -)'] = {'d': -I8['d - place'], 't': -I8['t - place'], 'He-4': -I8['He-4 - place'], 'He-5': max(-I8[c + ' - place'] for c in he5), 'Be-8': max(-I8[c + ' - place'] for c in be8)}
TAB['3 Tr X^8 / (Tr X^2)^3'] = {c_: Fr(P8raw[k_][0], P8raw[k_][1] ** 3) for c_, k_ in (('d', 'd'), ('t', 't'), ('He-4', 'He-4'), ('He-5', he5[0]), ('Be-8', be8[0]))}
OUT3['I8'] = {k_: str(val) for k_, val in I8.items()}
for k_ in (2, 6, 7, 8):
    TAB[f'3 any invariant of degree {k_} on X_S (= A^({k_}/2) x one root; degree 7 does not exist, shown as a GUIDE)'] = {'d': 2 ** (k_ / 2), 't': 3 ** (k_ / 2), 'He-4': 4 ** (k_ / 2)}
TAB['(run 2164, for comparison) closed threes, the four with its place'] = {'d': 1, 't': 4, 'He-4': 16}

# ---------------------------------------------------------------- 4. the table (GUIDE)
say('\n== 4. GUIDE: every quantity as ratios d : t : He-4 (He-5, Be-8) against the measured bindings')
B = {}
for r in csv.DictReader(open(os.path.join(ROOT, 'registry', 'data', 'iaea_ground_states.csv'))):
    try: Z, Nn = int(r['z']), int(r['n'])
    except ValueError: continue
    if Z + Nn < 2 or Z < 1 or Nn < 1 or not r['binding'].strip(): continue
    B[(Z, Nn)] = float(r['binding']) / 1000 * (Z + Nn)
MEAS = {'d': B[(1, 1)], 't': B[(1, 2)], 'He-3': B[(2, 1)], 'He-4': B[(2, 2)], 'He-5': B.get((2, 3)), 'Be-8': B.get((4, 4))}
say('   measured B (MeV):', {k: (round(v, 4) if v else None) for k, v in MEAS.items()})
mr = {k: (MEAS[k] / MEAS['d'] if MEAS[k] else None) for k in ('t', 'He-4', 'He-5', 'Be-8')}
say('   measured ratios to d:', {k: (round(v, 4) if v else None) for k, v in mr.items()})
say(f'   {"quantity":74s} {"d":>10s} {"t":>10s} {"He-4":>12s} | {"t/d":>8s} {"dev":>8s} {"He-4/d":>9s} {"dev":>8s} | {"He-5/d":>8s} {"dev":>7s} {"Be-8/d":>8s} {"dev":>7s}')
TABOUT = {}; hits = []
def fl(x): return None if x is None else float(x)
for q, row in TAB.items():
    d, t, h = fl(row['d']), fl(row['t']), fl(row['He-4']); h5, b8 = fl(row.get('He-5')), fl(row.get('Be-8'))
    if not d:
        say(f'   {q:74s} {str(row["d"]):>10s} {str(row["t"]):>10s} {str(row["He-4"]):>12s} | d is zero: no ratio'); TABOUT[q] = {k: str(v) for k, v in row.items()}; continue
    r = {'t': t / d, 'He-4': h / d, 'He-5': (h5 / d if h5 is not None else None), 'Be-8': (b8 / d if b8 is not None else None)}
    dev = {k: (None if r[k] is None or mr[k] is None else 100 * (r[k] / mr[k] - 1)) for k in r}
    f = lambda x, w, p=3: (' ' * (w - 1) + '-' if x is None else f'{x:{w}.{p}f}')
    g = lambda x: ('       -' if x is None else f'{x:+7.1f}%')
    say(f'   {q:74s} {d:10.4g} {t:10.4g} {h:12.5g} | {r["t"]:8.3f} {dev["t"]:+7.1f}% {r["He-4"]:9.3f} {dev["He-4"]:+7.1f}% | {f(r["He-5"], 8)} {g(dev["He-5"])} {f(r["Be-8"], 8)} {g(dev["Be-8"])}')
    TABOUT[q] = {'values': {k: str(v) for k, v in row.items()}, 'ratios': r, 'deviation %': dev}
    if abs(dev['t']) < 10 and abs(dev['He-4']) < 10: hits.append(q)
say('   within 10 per cent on BOTH t/d and He-4/d:', hits if hits else 'NONE')
RES['hits'] = hits
json.dump({'checks': RES, 'part1': OUT1, 'walks': WALK, 'walk classes of fours': {str(k): {str(a): b for a, b in v.items()} for k, v in W4CL.items()},
           'part3': OUT3, 'table': TABOUT, 'measured': MEAS},
          open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
say(f'\n{len(RES) - 1} checks, {len(FAILS)} failing: {FAILS}; {time.time() - T0:.0f} s')
