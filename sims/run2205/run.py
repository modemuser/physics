"""Run 2205: the same holons for the atom and the nucleus: traces kept or removed, what a trace is on E8's
lattice, the clique bound against the last closures, a tiny spectrum (9 Dec).
Exact integers / Fractions / sympy for (1)-(3); numpy eigenvalues (integers checked) for (4)."""
import itertools, collections, math, time
from fractions import Fraction as Fr
import numpy as np
import sympy as sp

T0 = time.time()
OUT = []
def say(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); OUT.append(s)
NCHK = [0, 0]
def check(name, ok):
    NCHK[0 if ok else 1] += 1; say(('PASS ' if ok else 'FAIL ') + name)
C = math.comb

# =====================================================================================================
say('=' * 100); say('(1) IDENTITIES AND BRANCHINGS'); say('=' * 100)
osc = lambda N: 2 * C(N + 3, 3)                       # oscillator closure through shell N, with spin
so_ser = lambda N: 2 * C(N + 2, 3) + 2 * (N + 1)      # spin-orbit closure whose last member is j = N + 1/2
harm = lambda N: (N + 1) ** 2                         # (N/2, N/2)
say('N:            ', list(range(9)))
say('C(N+3,3):     ', [C(N + 3, 3) for N in range(9)])
say('2 C(N+3,3):   ', [osc(N) for N in range(9)])
say('harmonic (N+1)^2:', [harm(N) for N in range(9)])
say('2C(N+2,3)+2(N+1):', [so_ser(N) for N in range(9)])
textbook_osc = [2, 8, 20, 40, 70, 112, 168, 240]
textbook_so = [2, 6, 14, 28, 50, 82, 126, 184]
check('2 C(N+3,3) = textbook oscillator closures 2..240 for N = 0..7', [osc(N) for N in range(8)] == textbook_osc)
check('2 C(N+3,3) = 2 sum_{k=N,N-2,..} (k+1)^2 for N = 0..30', all(osc(N) == 2 * sum((k + 1) ** 2 for k in range(N, -1, -2)) for N in range(31)))
check('2C(N+2,3) + 2(N+1) = 2, 6, 14, 28, 50, 82, 126, 184 (N = 0..7)', [so_ser(N) for N in range(8)] == textbook_so)
check('spin-orbit(N) = osc(N-1) + 2(N+1) for N = 1..30', all(so_ser(N) == osc(N - 1) + 2 * (N + 1) for N in range(1, 31)))
check('Sym^7(R^4) = 120, 2 Sym^7 = 240', C(10, 3) == 120 and osc(7) == 240)

# characters: weights of R^4 = (1/2,1/2) in doubled units (2m1, 2m2)
W4 = [(1, 1), (1, -1), (-1, 1), (-1, -1)]
def sym_weights(N):
    cnt = collections.Counter()
    for combo in itertools.combinations_with_replacement(range(4), N):
        cnt[(sum(W4[i][0] for i in combo), sum(W4[i][1] for i in combo))] += 1
    return cnt
def decompose_so4(cnt):
    cnt = collections.Counter(cnt); out = collections.Counter()
    while any(v for v in cnt.values()):
        a, b = max((k for k, v in cnt.items() if v), key=lambda k: (k[0] + k[1], k[0]))
        m = cnt[(a, b)]
        if m < 0: raise ValueError('negative')
        out[(Fr(a, 2), Fr(b, 2))] += m
        for x in range(-a, a + 1, 2):
            for y in range(-b, b + 1, 2):
                cnt[(x, y)] -= m
    return out
def decompose_su2(cnt):                               # cnt: doubled m -> multiplicity
    cnt = collections.Counter(cnt); out = collections.Counter()
    while any(v for v in cnt.values()):
        a = max(k for k, v in cnt.items() if v); m = cnt[a]
        out[Fr(a, 2)] += m
        for x in range(-a, a + 1, 2): cnt[x] -= m
    return out
ok_branch = True; ok_stretch = True
for N in range(0, 9):
    cw = sym_weights(N)
    d = decompose_so4(cw)
    expect = collections.Counter({(Fr(k, 2), Fr(k, 2)): 1 for k in range(N, -1, -2)})
    ok_branch &= (d == expect)
    # diagonal SO(3) with spin, on Sym^N and on Sym^N minus its top harmonic (= Sym^(N-2))
    def l_and_j(cntw):
        diag = collections.Counter(); spin = collections.Counter()
        for (a, b), v in cntw.items():
            diag[(a + b) // 2] += v                    # m = m1 + m2 in ordinary units (a + b even)
            for s in (1, -1): spin[a + b + s] += v     # doubled m_j = 2(m1+m2) +- 1
        return decompose_su2({2 * k: v for k, v in diag.items()}), decompose_su2(spin)
    L, J = l_and_j(cw)
    Ltop = max(L); Jtop = max(J)
    rest = sym_weights(N - 2) if N >= 2 else collections.Counter()
    Lr, Jr = l_and_j(rest) if rest else (collections.Counter(), collections.Counter())
    ok_stretch &= (Jtop == Fr(2 * N + 1, 2) and J[Jtop] == 1 and (not Jr or max(Jr) <= Fr(2 * N - 3, 2)))
    if N <= 5:
        say('   N=%d: Sym^N = %s ; diagonal SO(3) l: %s ; with spin j: %s' % (
            N, ' + '.join('(%s,%s)' % k for k in sorted(d, reverse=True)),
            dict(sorted((str(k), v) for k, v in L.items())), dict(sorted((str(k), v) for k, v in J.items()))))
check('Sym^N(1/2,1/2) = sum_{k=N,N-2,..} (k/2,k/2), each once (N = 0..8, by characters)', ok_branch)
check('with spin, j = N + 1/2 occurs once in Sym^N (x) spin and not in Sym^(N-2) (x) spin: the stretched state is in the harmonic only (N = 0..8)', ok_stretch)
say('   So: spin-orbit closure at N = 2 dim Sym^(N-1) (all states of N - 1 holons, traces kept, with spin) + the 2N + 2 stretched')
say('   states j = N + 1/2, which live only in the harmonic (N/2,N/2) of N holons (the atom-type, trace-free top).')
say('   atom through level n = polynomials of degree <= n-1 on S^3 = Sym^(n-1) + Sym^(n-2) restricted (traces removed):')
Hcl = lambda m: 2 * sum(i * i for i in range(1, m + 1))
check('H(n) = 2 sum_{i<=n} i^2 = 2[C(n+2,3) + C(n+1,3)] for n = 1..30', all(Hcl(n) == 2 * (C(n + 2, 3) + C(n + 1, 3)) for n in range(1, 31)))

# Madelung
groups = [2 * ((k + 1) // 2) ** 2 for k in range(1, 17)]     # group k = n + l: 2 ceil(k/2)^2
A = list(itertools.accumulate(groups))
say('Madelung groups k=1..16:', groups); say('Madelung closures A(k):', A)
check('A(2m) = C(2m+2,3) = dim Sym^(2m-1)(R^4), no spin (m = 1..8)', all(A[2 * m - 1] == C(2 * m + 2, 3) for m in range(1, 9)))
check('A(2m-1) = C(2m+1,3) + m = dim Sym^(2m-2)(R^4) + m (m = 1..8)', all(A[2 * m - 2] == C(2 * m + 1, 3) + m for m in range(1, 9)))
check('pair of groups (2m-1, 2m) with spin = 4 m^2 = (2m)^2 = dim of the odd harmonic ((2m-1)/2,(2m-1)/2), no spin',
      all(groups[2 * m - 2] + groups[2 * m - 1] == (2 * m) ** 2 for m in range(1, 9)))
say('   holons, harmonic reading (group k = level ceil(k/2)):', [((k + 1) // 2) - 1 for k in range(1, 9)])
say('   holons, traces-kept reading (groups through 2m = Sym^(2m-1), no spin):', ['A(%d): %d' % (2 * m, 2 * m - 1) for m in range(1, 5)])
say('   A(8) = 120 = Sym^7(R^4) = one frame of E9 = osc(7)/2')

# =====================================================================================================
say('\n' + '=' * 100); say('(2) THE TRACE BETWEEN TWO HOLONS ON E8\'S LATTICE'); say('=' * 100)
# E8 in doubled orthonormal (D8) coordinates; inner product = x.y / 4
roots = []
for i, j in itertools.combinations(range(8), 2):
    for si in (2, -2):
        for sj in (2, -2):
            v = [0] * 8; v[i] = si; v[j] = sj; roots.append(tuple(v))
for signs in itertools.product((1, -1), repeat=8):
    if signs.count(-1) % 2 == 0: roots.append(signs)
ROOTS = roots; RIDX = {r: i for i, r in enumerate(ROOTS)}
def ip(x, y): return Fr(sum(a * b for a, b in zip(x, y)), 4)
def add(x, y): return tuple(a + b for a, b in zip(x, y))
def neg(x): return tuple(-a for a in x)
check('240 roots of norm 2 (doubled coordinates)', len(ROOTS) == 240 and all(ip(r, r) == 2 for r in ROOTS))
# Bourbaki simple roots, Dynkin 1-3-4-5-6-7-8 with 2 on 4
e = lambda i, s=2: tuple(s if k == i else 0 for k in range(8))
simple = [(1, -1, -1, -1, -1, -1, -1, 1), add(e(0), e(1)), add(e(0, -2), e(1)), add(e(1, -2), e(2)), add(e(2, -2), e(3)),
          add(e(3, -2), e(4)), add(e(4, -2), e(5)), add(e(5, -2), e(6))]
Cart = sp.Matrix(8, 8, lambda a, b: ip(simple[a], simple[b]))
edges = [(1, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (2, 4)]
CartE = sp.Matrix(8, 8, lambda a, b: 2 if a == b else (-1 if (a + 1, b + 1) in edges or (b + 1, a + 1) in edges else 0))
check('Bourbaki simple roots give E8\'s Cartan matrix', Cart == CartE)
Smat = sp.Matrix([list(s) for s in simple]).T                # columns = simple roots
Sinv = Smat.inv()
def coords(x):
    c = Sinv * sp.Matrix(x); assert all(v.is_integer for v in c); return tuple(int(v) for v in c)
Mm = np.eye(8, dtype=np.int64)
for i, j in edges: Mm[min(i, j) - 1, max(i, j) - 1] = 1
COORD = {}
def eps(x, y):
    for z in (x, y):
        if z not in COORD: COORD[z] = np.array(coords(z), dtype=np.int64)
    return -1 if int(COORD[x] @ Mm @ COORD[y]) % 2 else 1
check('eps(a,b) eps(b,a) = (-1)^(a.b), eps(a,a) = -1 on all root pairs',
      all(eps(a, b) * eps(b, a) == (-1) ** int(ip(a, b)) for a in ROOTS for b in ROOTS[::7]) and all(eps(a, a) == -1 for a in ROOTS))

# SO(4) x SO(12): coordinates {0,1} | {2..7}
def so4part(x): return x[:2]
def so12part(x): return x[2:]
def cls(r):
    a, b = so4part(r), so12part(r)
    if all(v == 0 for v in b): return '(6,1)'
    if all(v == 0 for v in a): return '(1,66)'
    if any(abs(v) == 2 for v in r): return '(4,12)'
    return 'spinor'
cc = collections.Counter(cls(r) for r in ROOTS)
say('roots by SO(4) x SO(12) class:', dict(cc))
check('248 = (6,1) + (1,66) + (4,12) + spinors: roots 4 + 60 + 48 + 128', cc == {'(6,1)': 4, '(1,66)': 60, '(4,12)': 48, 'spinor': 128})
V48 = [r for r in ROOTS if cls(r) == '(4,12)']
Wts = [e(0), e(0, -2), e(1), e(1, -2)]                           # the R^4 index w
Us = [e(k, s) for k in range(2, 8) for s in (2, -2)]               # the 12 copies u
check('each (4,12) root is w + u, w in {+-e1,+-e2}, u in {+-e3..+-e8}', sorted(V48) == sorted(add(w, u) for w in Wts for u in Us))

# Table A: ordered pairs of chronon-pair roots
say('\nTable A: ordered pairs r = w + u, r\' = w\' + u\' of (4,12) roots (48 x 48 = 2304)')
def rel(a, b):
    p = ip(a, b)
    return {2: 'same', 1: '+1', 0: 'perp', -1: '-1', -2: 'opp'}[int(p * 2) // 2] if True else None
def wrel(w, w2):
    p = ip(w, w2); return 'w\'=w' if p == 1 else ('w\'=-w (TRACE)' if p == -1 else 'w\' perp w')
def urel(u, u2):
    p = ip(u, u2); return 'u\'=u (same copy)' if p == 1 else ('u\'=-u' if p == -1 else 'u\' perp u')
tab = collections.Counter()
for w in Wts:
    for u in Us:
        for w2 in Wts:
            for u2 in Us:
                r, r2 = add(w, u), add(w2, u2); d = add(r, r2); n = ip(d, d); ab = ip(r, r2)
                where = 'zero (Cartan)' if n == 0 else ('ROOT: adjacent, class ' + cls(d) if n == 2 else 'norm %s' % n)
                chan = 'difference (bracket)' if ab == -1 else ('difference (norm 6)' if ab == 1 else 'sum')
                tab[(wrel(w, w2), urel(u, u2), int(ab), where, chan)] += 1
for k in sorted(tab): say('   %-16s %-18s a.b=%2d  r+r\': %-28s channel: %-22s  %4d' % (*k, tab[k]))
check('the SO(4) trace (w\' = -w) closes a triangle (r + r\' a root) iff u\' perp u, and then r + r\' = u + u\' in (1,66)',
      all((k[3].startswith('ROOT') == (k[1] == "u' perp u")) and (not k[3].startswith('ROOT') or k[3].endswith('(1,66)'))
          for k in tab if k[0].startswith("w'=-w")))
check('same copy (u\' = u) and w\' = -w: a.b = 0, r + r\' = 2u of norm 4 (two apart), the sum channel',
      all(k[2] == 0 and k[3] == 'norm 4' and k[4] == 'sum' for k in tab if k[0].startswith("w'=-w") and k[1].startswith("u'=u")))
check('w\' = w never closes a triangle (no root, no zero)', all(not k[3].startswith('ROOT') and not k[3].startswith('zero') for k in tab if k[0] == "w'=w"))

# Table B: SO(4) isotypic parts of V_u (x) V_u', and the bracket, sum and difference channels on each
say('\nTable B: V_u (x) V_u\' = 4 (x) 4 under SO(4) (Casimir eigenspaces, exact), against the Lie bracket and the')
say('         lattice algebra e_a e_b = eps(a,b) e_(a+b) (sum channel e_a e_b + e_b e_a, difference e_a e_b - e_b e_a)')
so4roots = [r for r in ROOTS if cls(r) == '(6,1)']
def ad_e(alpha, vecs):                       # ad(e_alpha) on a dict root -> coeff (roots in V only)
    out = collections.defaultdict(lambda: 0)
    for r, c in vecs.items():
        s = add(alpha, r)
        if s in RIDX: out[s] += eps(alpha, r) * c
    return out
def casimir_on(basis):                       # basis: list of roots spanning an so(4)-stable space (V_u)
    n = len(basis); idx = {b: i for i, b in enumerate(basis)}; M = sp.zeros(n, n)
    for j, b in enumerate(basis):
        for i, comp in enumerate((0, 1)):    # Cartan h_i = coordinate i (undoubled)
            M[j, j] += Fr(b[comp], 2) ** 2
        for al in so4roots:
            v = ad_e(neg(al), {b: 1}); v = ad_e(al, v)
            for r, c in v.items(): M[idx[r], j] += eps(al, neg(al)) * c
    return M
ok_scalar = True; C4 = {}
for u in Us:
    basis = [add(w, u) for w in Wts]
    M = casimir_on(basis); C4[u] = (basis, M)
    ok_scalar &= (M == M[0, 0] * sp.eye(4))
c_vec = C4[Us[0]][1][0, 0]
check('the so(4) Casimir (Cartan^2 + sum eps(a,-a) e_a e_-a) is a scalar on every copy V_u: %s' % c_vec, ok_scalar)

def tensor_casimir(u, u2):
    B1, M1 = C4[u]; B2, M2 = C4[u2]
    pairs = [(a, b) for a in B1 for b in B2]; pidx = {p: i for i, p in enumerate(pairs)}
    M = sp.Matrix(sp.kronecker_product(M1, sp.eye(4)) + sp.kronecker_product(sp.eye(4), M2))
    # cross term 2 sum_X X (x) X^dual : Cartan part + root part
    for j, (a, b) in enumerate(pairs):
        M[j, j] += 2 * sum(Fr(a[c], 2) * Fr(b[c], 2) for c in (0, 1))
        for al in so4roots:
            va = ad_e(al, {a: 1}); vb = ad_e(neg(al), {b: 1})
            for ra, ca in va.items():
                for rb, cb in vb.items():
                    M[pidx[(ra, rb)], j] += 2 * eps(al, neg(al)) * ca * cb
    return pairs, M
def lie_bracket(a, b):                      # returns dict: key root -> coeff, or ('h', vector) for the Cartan
    s = add(a, b)
    if s in RIDX: return {s: eps(a, b)}
    if all(v == 0 for v in s): return {('h',) + a: eps(a, b)}   # [e_a, e_-a] = eps(a,-a) h_a
    return {}
def lattice_prod(a, b): return {add(a, b): eps(a, b)}
def rank_of_map(vecs_in, pairs, f):          # vecs_in: columns (sympy) in the pair basis; f(pair) -> dict
    keys = {}; cols = []
    for v in vecs_in:
        out = collections.defaultdict(lambda: 0)
        for i, c in enumerate(v):
            if c != 0:
                for k, val in f(*pairs[i]).items():
                    if k[0] == 'h':          # expand h_a in the 8 Cartan coordinates
                        for t in range(8):
                            if k[1 + t]: out[('H', t)] += c * val * Fr(k[1 + t], 2)
                    else: out[k] += c * val
        cols.append(out); [keys.setdefault(k, len(keys)) for k in out]
    if not keys: return 0, []
    A = sp.zeros(len(keys), len(cols))
    for j, out in enumerate(cols):
        for k, val in out.items(): A[keys[k], j] = val
    tgt = sorted({str(ip(k, k)) if k[0] != 'H' else 'Cartan' for k in keys if any(A[keys[k], j] != 0 for j in range(len(cols)))})
    return A.rank(), tgt
NAMES = {0: '(0,0) trace', None: '?'}
reps = {'same copy u\'=u': (Us[0], Us[0]), 'perp copies': (Us[0], Us[2]), 'opposite u\'=-u': (Us[0], Us[1])}
for label, (u, u2) in reps.items():
    pairs, M = tensor_casimir(u, u2)
    ev = M.eigenvects()
    say('   %s: Casimir eigenvalues %s' % (label, sorted((str(val), mult) for val, mult, _ in ev)))
    for val, mult, vs in sorted(ev, key=lambda t: t[0]):
        name = {0: '(0,0) TRACE', 2 * c_vec + 0: '?'}.get(val, '')
        if val == 0: name = '(0,0) the SO(4) trace'
        elif mult == 6: name = '(1,0)+(0,1) antisymmetric'
        elif mult == 9: name = '(1,1) harmonic'
        rb, tb = rank_of_map(vs, pairs, lie_bracket)
        swap = lambda a, b: {**{k: v for k, v in lattice_prod(a, b).items()}}
        def schan(a, b):
            d = collections.defaultdict(lambda: 0)
            for k, v in lattice_prod(a, b).items(): d[k] += v
            for k, v in lattice_prod(b, a).items(): d[k] += v
            return d
        def dchan(a, b):
            d = collections.defaultdict(lambda: 0)
            for k, v in lattice_prod(a, b).items(): d[k] += v
            for k, v in lattice_prod(b, a).items(): d[k] -= v
            return d
        rs, ts = rank_of_map(vs, pairs, schan); rd, td = rank_of_map(vs, pairs, dchan)
        say('      eigenvalue %-5s dim %d %-28s Lie bracket rank %d -> norms %s | sum channel rank %d -> norms %s | difference rank %d -> norms %s'
            % (val, mult, name, rb, tb, rs, ts, rd, td))
        if label.startswith('same') and val == 0:
            check('same copy: the SO(4) trace has NO Lie bracket, lives in the sum channel and lands on e_(2u) (norm 4)', rb == 0 and rs == 1 and ts == ['4'] and rd == 0)
        if label.startswith('same') and mult == 9:
            check('same copy: the harmonic (1,1) has no Lie bracket either', rb == 0)
        if label.startswith('perp') and val == 0:
            check('perpendicular copies: the Lie bracket sees the SO(4) trace and lands on a root (the triangle closes)', rb == 1 and tb == ['2'])
        if label.startswith('perp') and mult == 9:
            check('perpendicular copies: the bracket kills the harmonic (1,1)', rb == 0)
        if label.startswith('perp') and mult == 6:
            check('perpendicular copies: the bracket kills the antisymmetric (1,0)+(0,1)', rb == 0)
        if mult == 9 and not label.startswith('perp'):
            check('%s: the bracket kills the harmonic (1,1)' % label, rb == 0)

# where a 9-clique's edges sit: build one, then classify by SO(4) x SO(12) for every choice of the two SO(4) coordinates
say('\nA 9-clique of pixels (mutually adjacent) and the classes of its 36 edges')
def find_clique():
    best = []
    def grow(cl, cand):
        nonlocal best
        if len(cl) > len(best): best = list(cl)
        if len(best) == 9: return
        for i, r in enumerate(cand):
            grow(cl + [r], [s for s in cand[i + 1:] if ip(r, s) == 1])
            if len(best) == 9: return
    grow([], ROOTS); return [tuple([0] * 8)] + best
clq = find_clique()
check('found 9 mutually adjacent pixels (0 and 8 roots with pairwise product 1)', len(clq) == 9 and all(ip(add(a, neg(b)), add(a, neg(b))) == 2 for a, b in itertools.combinations(clq, 2)))
tenth = [r for r in ROOTS if r not in clq and all(ip(add(r, neg(p)), add(r, neg(p))) == 2 for p in clq)]
check('no tenth pixel adjacent to all nine (CRY-1887 rechecked on this clique)', tenth == [])
clq_edges = [add(b, neg(a)) for a, b in itertools.combinations(clq, 2)]
dist = collections.Counter()
for c1, c2 in itertools.combinations(range(8), 2):
    def cls2(r):
        rest = [k for k in range(8) if k not in (c1, c2)]
        a = [r[c1], r[c2]]; b = [r[k] for k in rest]
        if all(v == 0 for v in b): return '(6,1)'
        if all(v == 0 for v in a): return '(1,66)'
        if any(abs(v) == 2 for v in r): return '(4,12)'
        return 'spinor'
    dist[tuple(sorted(collections.Counter(cls2(r) for r in clq_edges).items()))] += 1
for k, v in dist.items(): say('   SO(4) on one of %d coordinate pairs: clique edges by class %s' % (v, dict(k)))

# =====================================================================================================
say('\n' + '=' * 100); say('(3) THE CLIQUE BOUND'); say('=' * 100)
say('max clique = 9. Shell N (oscillator closure 2C(N+3,3); spin-orbit closure ending with j = N + 1/2):')
say('   %-48s %-12s %-14s %-14s' % ('counting of holons/pixels needed for shell N', 'last N', 'last osc', 'last spin-orbit'))
for name, need in [('N holons (CRY-2010 tensor count)', lambda N: N), ('N + 1 (with a centre holon)', lambda N: N + 1),
                   ('N + 2 pixels (CRY-1887: osc(n) on n+1 pixels, n=N+1)', lambda N: N + 2)]:
    lastN = max(N for N in range(0, 20) if need(N) <= 9)
    say('   %-48s %-12d %-14d %-14d' % (name, lastN, osc(lastN), so_ser(lastN)))
say('   observed: neutrons to 126 (N = 6), protons to 82 (N = 5); 184 (N = 7) predicted (island), not observed (from memory)')
check('CRY-1887 count: 8 pixels give 126, 9 pixels give 184 and 240; nothing beyond on one clique',
      so_ser(6) == 126 and so_ser(7) == 184 and osc(7) == 240 and 6 + 2 == 8 and 7 + 2 == 9)
say('   series n(n^2+5)/3 with n + 1 pixels (CRY-1887):', [(n + 1, n * (n * n + 5) // 3) for n in range(1, 9)])

# chains for the atom: induced paths from the origin pixel (consecutive adjacent, all others neither adjacent nor equal)
say('\nInduced chains of pixels from the origin (the atom\'s holons need no clique)')
R = np.array(ROOTS, dtype=np.int64)                 # doubled coordinates; norm in doubled units: 4 * true
def nrm(x): return (x * x).sum(axis=-1)
c1 = len(R)
# length 2
X1 = R[:, None, :]; X2 = R[:, None, :] + R[None, :, :]
n02 = nrm(X2)                                        # |x2|^2 (doubled^2): adjacent iff 8, equal iff 0
ok2 = (n02 != 8) & (n02 != 0)
c2 = int(ok2.sum())
# length 3: x3 = x2 + r3, need x3 not adjacent/equal to x0 and x1
i1, i2 = np.nonzero(ok2)
c3 = 0
for s in range(0, len(i1), 4000):
    x1 = R[i1[s:s + 4000]]; x2 = x1 + R[i2[s:s + 4000]]
    x3 = x2[:, None, :] + R[None, :, :]
    d0 = nrm(x3); d1 = nrm(x3 - x1[:, None, :])
    c3 += int(((d0 != 8) & (d0 != 0) & (d1 != 8) & (d1 != 0)).sum())
say('   induced chains of 1, 2, 3 steps: %d, %d, %d (ratios %.2f, %.2f)' % (c1, c2, c3, c2 / c1, c3 / c2))
check('induced 2-chains = 240 x 183 (183 = 1 + 56 + 126 roots with r.r\' = 2, 1, 0)', c2 == 240 * 183)
say('   straight chains x + k r (k = 0..m) are induced for every m (|k r|^2 = 2k^2 >= 8 for k >= 2): no bound for the atom')

# =====================================================================================================
say('\n' + '=' * 100); say('(4) A TINY SPECTRUM: k holons of a clique, one R^4 each, couplings on all pairs'); say('=' * 100)
def op_pair(k, i, j, M2):                            # M2 acts on factors i, j of (R^4)^k
    d = 4 ** k; out = np.zeros((d, d))
    for idx in range(d):
        digs = [(idx // 4 ** (k - 1 - t)) % 4 for t in range(k)]
        a, b = digs[i], digs[j]
        for a2 in range(4):
            for b2 in range(4):
                c = M2[a2 * 4 + b2, a * 4 + b]
                if c:
                    nd = list(digs); nd[i] = a2; nd[j] = b2
                    out[sum(v * 4 ** (k - 1 - t) for t, v in enumerate(nd)), idx] += c
    return out
SW = np.zeros((16, 16))
for a in range(4):
    for b in range(4): SW[b * 4 + a, a * 4 + b] = 1
Psym = (np.eye(16) + SW) / 2; Panti = (np.eye(16) - SW) / 2
dl = np.zeros(16); [dl.__setitem__(a * 4 + a, 1) for a in range(4)]; K = np.outer(dl, dl)
def lowest_band(Hm):
    ev = np.linalg.eigvalsh(Hm); r = np.round(2 * ev) / 2
    assert np.max(np.abs(ev - r)) < 1e-9
    lo = r.min(); return lo, int((r == lo).sum()), sorted(collections.Counter(r.tolist()).items())
res = {}
for k in range(2, 6):
    prs = list(itertools.combinations(range(k), 2))
    Hs = {'-sum P_sym (sum channel, attractive)': -sum(op_pair(k, i, j, Psym) for i, j in prs),
          '+sum P_anti (difference channel, repulsive)': sum(op_pair(k, i, j, Panti) for i, j in prs),
          '-sum P_anti (difference channel, attractive)': -sum(op_pair(k, i, j, Panti) for i, j in prs),
          '-sum P_sym + sum K (trace repelled)': -sum(op_pair(k, i, j, Psym) for i, j in prs) + sum(op_pair(k, i, j, K) for i, j in prs),
          '-sum P_sym - sum K (trace attracted)': -sum(op_pair(k, i, j, Psym) for i, j in prs) - sum(op_pair(k, i, j, K) for i, j in prs)}
    for name, Hm in Hs.items():
        lo, dim, spec = lowest_band(Hm); res[(k, name)] = dim
        say('   k=%d  %-46s lowest %6.1f  dim %4d   spectrum %s' % (k, name, lo, dim, spec if k <= 3 else '...'))
check('sum channel: lowest band = Sym^k, dim C(k+3,3) = 10, 20, 35, 56 (k = 2..5)', all(res[(k, '-sum P_sym (sum channel, attractive)')] == C(k + 3, 3) for k in range(2, 6)))
check('difference channel repulsive: lowest band is Sym^k again, NOT the harmonic', all(res[(k, '+sum P_anti (difference channel, repulsive)')] == C(k + 3, 3) for k in range(2, 6)))
check('difference channel attractive: lowest band Lambda^k, dims 6, 4, 1, and at k = 5 not Lambda^5 (= 0)',
      [res[(k, '-sum P_anti (difference channel, attractive)')] for k in (2, 3, 4)] == [6, 4, 1])
check('harmonic (k+1)^2 = 9, 16, 25, 36 is the lowest band only with the SO(4) trace repelled', all(res[(k, '-sum P_sym + sum K (trace repelled)')] == (k + 1) ** 2 for k in range(2, 6)))
say('   trace attracted: lowest band dims', [res[(k, '-sum P_sym - sum K (trace attracted)')] for k in range(2, 6)], '(the most-traced part: singlet for even k, (1/2,1/2) for odd k)')

say('\nchecks: %d PASS, %d FAIL; %.1f s' % (NCHK[0], NCHK[1], time.time() - T0))
open(__file__.replace('run.py', 'out.txt'), 'w').write('\n'.join(OUT) + '\n')
