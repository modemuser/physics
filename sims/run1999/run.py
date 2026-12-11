"""Run 1999 (Lead A: A2, A3, A4 + Run 1998's half-turn ladder):
1. Reflection orders & W(E8) x W(A_{n-9}) conjugacy (A3): constructive conjugator never moving node 9;
   invariance of mu^2, y_sym, and k+ ratios across orders; restoration of e^c ladder; 256 E8 orders on older labels.
2. mu^2 vs E12 frame m^2 = (3/4)T^2 - |s|^2 (A2), and storey scan n = 12, 13, 14, 18, 25, 38.
3. Identifying the reversal R in W(E8) (A4): matrix, eigenvalues, det, tr, R W R = W^-1, fixed/anti-fixed subsystems,
   action on 5 places & E12 frames, and relation to c_n -> c_n^-1 conjugator g_8, g_L.
4. Exact algebra of the half-turn ladder & universal whole/half-turn roots: R a = +- W^m a vs y_sym;
   bit polynomials B_a(x) of the 6 half-turn ladder states; action of s_7, s_8, +alpha_7, +alpha_8, C4 on y.

Exact arithmetic: integer matrices, Q(lambda_n) modulo Salem factor, Z[x], Fractions.
mpmath (70 dps) for display and pre-screens only. src/python/physics/ read-only."""
import sys; sys.dont_write_bytecode = True
import os, json, time, itertools
from fractions import Fraction as Fr
from collections import Counter, defaultdict
import numpy as np, sympy as sp, mpmath as mp
import physics.spacetime as ST, physics.tick as Tk, physics.labels as Lb, physics.frame as Fm
from physics.e8 import ROOTS, CARTAN, THETA, S as S8, inner, neg, act

mp.mp.dps = 70
HERE = os.path.dirname(os.path.abspath(__file__))
x = sp.symbols('x')
R = list(ROOTS)
Rs = set(R)
IDX = {r: i for i, r in enumerate(R)}
STD = list(Tk.STANDARD_ORDER)
C8 = np.array(CARTAN.tolist(), dtype=object)

LOG = []
def say(*a):
    s = ' '.join(str(t) for t in a)
    print(s)
    LOG.append(s)
    sys.stdout.flush()

def nf(v, d=8):
    return mp.nstr(v, d)

OUT = {}

# ------------------------------------------------------------------ storey, Field, analyse, compute (from run 1998)
def storey(n):
    k = n - 8
    C = sp.Matrix(ST.cartan(n))
    L = ST.null_links(n)
    Bm = sp.zeros(n, n)
    for i in range(8):
        Bm[i, i] = 1
    for j in range(k):
        for i in range(n):
            Bm[i, 8 + j] = L[j][i]
    assert abs(Bm.det()) == 1
    G = Bm.T * C * Bm
    assert G[:8, :8] == sp.Matrix(CARTAN.tolist()) and G[:8, 8:].is_zero_matrix
    assert G[8:, 8:] == sp.Matrix(k, k, lambda i, j: 0 if i == j else -1)
    Bi = Bm.inv()
    Sx = {}
    for node in range(1, n + 1):
        e = sp.zeros(n, 1)
        e[node - 1] = 1
        Sx[node] = np.array((Bi * (sp.eye(n) - e * (e.T * C)) * Bm).tolist(), dtype=object)
    def word(order):
        M = np.array(sp.eye(n).tolist(), dtype=object)
        for i in order:
            M = Sx[9 if i == 0 else i].dot(M)
        return M
    return dict(n=n, k=k, G=np.array(G.tolist(), dtype=object), Sx=Sx, word=word)

class Field:
    def __init__(self, S):
        self.S = S
        self.d = len(S) - 1
        assert S[-1] == 1 and S[0] == 1
        inv = self.red([-c for c in S[1:]])
        assert self.mul(inv, self.red([0, 1])) == self.red([1])
        self.ipw = [self.red([1])]
        for _ in range(self.d - 1):
            self.ipw.append(self.mul(self.ipw[-1], inv))
        self.inv = inv
    def red(self, p):
        p = list(p)
        while len(p) > self.d:
            c = p.pop()
            if c:
                for i in range(self.d):
                    p[len(p) - self.d + i] -= c * self.S[i]
        return p + [0] * (self.d - len(p))
    def mul(self, a, b):
        out = [0] * (len(a) + len(b) - 1)
        for i, u in enumerate(a):
            if u:
                for j, v in enumerate(b):
                    out[i + j] += u * v
        return self.red(out)
    def lampow(self, r):
        base = self.red([0, 1]) if r >= 0 else self.inv
        p = self.red([1])
        for _ in range(abs(r)):
            p = self.mul(p, base)
        return p
    def sig(self, p):
        out = [0] * self.d
        for i, c in enumerate(p):
            if c:
                for j in range(self.d):
                    out[j] += c * self.ipw[i][j]
        return out

def ev(p, lam):
    return mp.polyval([mp.mpf(int(c)) for c in reversed(p)], lam)

def analyse(n, T, G):
    P = sp.Poly(sp.Matrix(T.tolist()).charpoly(x).as_expr(), x)
    fac = sp.factor_list(P.as_expr())[1]
    cyc, sal = [], []
    for f, e in fac:
        fp = sp.Poly(f, x)
        rts = fp.nroots(n=30)
        (sal if any(abs(abs(complex(r)) - 1) > 1e-9 for r in rts) else cyc).append((fp, e))
    assert len(sal) == 1 and sal[0][1] == 1
    Sp = sal[0][0]
    S = [int(c) for c in reversed(Sp.all_coeffs())]
    d = len(S) - 1
    assert S == S[::-1]
    Cy = sp.Poly(1, x)
    for f, e in cyc:
        Cy = Cy * f**e
    cy = [int(c) for c in reversed(Cy.all_coeffs())]
    F = Field(S)
    I = np.array(sp.eye(n).tolist(), dtype=object)
    pw = [I]
    for _ in range(max(d, len(cy))):
        pw.append(T.dot(pw[-1]))
    CyT = sum((cy[i] * pw[i] for i in range(len(cy))), I * 0)
    M = [CyT.dot(pw[kk]) for kk in range(d)]
    A = [sum((S[kk + m + 1] * M[kk] for kk in range(d - m)), I * 0) for m in range(d)]
    Dp = sp.rem(Cy.as_expr() * sp.diff(Sp.as_expr(), x), Sp.as_expr(), x)
    Dc = [int(c) for c in reversed(sp.Poly(Dp, x).all_coeffs())]
    Dc = Dc + [0] * (d - len(Dc))
    lam = mp.findroot(lambda z: ev(S, z),
                      max(float(r.as_real_imag()[0]) for r in Sp.nroots(n=30) if abs(sp.im(r)) < 1e-20),
                      tol=mp.mpf(10)**(-60))
    return dict(cycl=[(str(f.as_expr()), e) for f, e in cyc], Sp=Sp, S=S, d=d, F=F, A=A, D=Dc, lam=lam, P=P)

def compute(n, name, order, st, base_an=None):
    G = st['G']
    T = st['word'](order)
    assert (T.T.dot(G).dot(T) == G).all()
    an = analyse(n, T, G)
    if base_an is not None:
        assert an['S'] == base_an['S'] and an['D'] == base_an['D'] and an['P'] == base_an['P']
    F, A, D, lam, d = an['F'], an['A'], an['D'], an['lam'], an['d']
    mu_ = 1 / lam
    Dp, Dm = ev(D, lam), ev(D, mu_)
    def Ncol(z, j):
        return [ev([int(A[m][i, j]) for m in range(d)], z) for i in range(n)]
    cp, cm = Ncol(lam, 8), Ncol(mu_, 8)
    up = [v / cp[8] for v in cp]
    um = [v / cm[8] for v in cm]
    Gf = lambda u, v: sum(u[i] * mp.mpf(int(G[i, j])) * v[j] for i in range(n) for j in range(n) if G[i, j] != 0)
    upum = Gf(up, um)
    rows = [[int(A[m][8, j]) for j in range(8)] for m in range(d)]
    num = {r: [sum(rows[m][j] * r[j] for j in range(8)) for m in range(d)] for r in R}
    snum = {r: F.sig(num[r]) for r in R}
    A8 = [A[m][:8, :8] for m in range(d)]
    q = {}
    for r in R:
        a = np.array(r, dtype=object)
        Ca = C8.dot(a)
        q[r] = [int(Ca.dot(A8[m]).dot(a)) for m in range(d)]
    sD = F.sig(D)
    assert all(F.mul(q[r], sD) == F.mul(F.sig(q[r]), D) for r in R)
    kp = {r: ev(num[r], lam) / Dp for r in R}
    km = {r: ev(num[r], mu_) / Dm for r in R}
    mu2 = {r: 2 * ev(q[r], lam) / Dp for r in R}
    y = {r: mp.log(abs(kp[r] / km[r])) / 2 for r in R}
    return dict(n=n, name=name, order=list(order), T=T, G=G, F=F, A=A, D=D, S=an['S'], lam=lam, d=d,
                up=up, um=um, upum=upum, num=num, snum=snum, q=q, kp=kp, km=km, mu2=mu2, y=y,
                cycl=an['cycl'], Sp=an['Sp'], Dp=Dp, Dm=Dm, an=an)

def exact_turns(X, a, b):
    """2 (y_a - y_b) / ln lambda as exact integer t if num_a sig(num_b) = +- lambda^t sig(num_a) num_b, else None."""
    F = X['F']; lam = X['lam']
    t = 2 * (X['y'][a] - X['y'][b]) / mp.log(lam)
    ti = int(mp.nint(t))
    if abs(t - ti) > mp.mpf(10)**(-30):
        return None
    lhs = F.mul(X['num'][a], X['snum'][b])
    rhs = F.mul(F.lampow(ti), F.mul(X['snum'][a], X['num'][b]))
    if lhs == rhs or lhs == [-v for v in rhs]:
        return ti
    return None

# ------------------------------------------------------------------ labels & E8 helpers
old = {r: Lb.old_label(r) for r in R}
tk = {r: Lb.tick_frame_label(r) for r in R}
matter = Lb.matter_roots()
PN = {0: '1', 1: '2', 2: '3', 3: '4', 4: 'X'}
def places(r):
    l = tk[r].generation
    if l is None:
        return None
    return frozenset([l[1]]) if l[0] == '1' else frozenset(l[1]) if l[0] == '2' else None
def pn(p):
    return ''.join(PN[i] for i in sorted(p)) if p else '-'

W = Tk.tick_matrix(STD)
Wp = [np.eye(8, dtype=np.int64)]
for _ in range(30):
    Wp.append(W @ Wp[-1])
def act8(M, r):
    return tuple(int(v) for v in M @ np.array(r, dtype=np.int64))

bits = {r: Tk.bits(r) for r in R}
def sto(r):
    return max(i + 1 for i in range(8) if r[i] != 0)

BYOLD = defaultdict(dict)
for r in matter:
    l = old[r]
    if l.generation > 0:
        BYOLD[(l.kind, str(l.colour), str(l.T3))][l.generation] = r

FR = np.array([[Fm.frame(tuple(1 if j == i else 0 for j in range(8)))[q] for i in range(8)] for q in range(4)], dtype=object)
C4 = Tk.turn_of_four()

# ------------------------------------------------------------------ tree conjugator (never moving node 9)
def tree_edges(n):
    return [(1, 3), (3, 4), (2, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)] + [(k, k + 1) for k in range(9, n)]

def find_conjugator_flips(n, order_src, order_dst):
    """Return list of nodes in ({1..8} union {10..n}) whose sequential source/sink flips
    transform order_src's E_n tree orientation into order_dst's, NEVER moving node 9."""
    edges = tree_edges(n)
    adj = defaultdict(list)
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    def norm_order(ord_):
        return [9 if v == 0 else v for v in ord_]
    ps = {v: i for i, v in enumerate(norm_order(order_src))}
    pd = {v: i for i, v in enumerate(norm_order(order_dst))}
    cur = {}
    tgt = {}
    for u, v in edges:
        cur[(u, v)] = (ps[u] < ps[v])
        cur[(v, u)] = not cur[(u, v)]
        tgt[(u, v)] = (pd[u] < pd[v])
        tgt[(v, u)] = not tgt[(u, v)]
    # BFS tree rooted at 9
    parent = {9: None}
    children = defaultdict(list)
    bfs_nodes = []
    q = [9]
    while q:
        u = q.pop(0)
        for v in adj[u]:
            if v not in parent:
                parent[v] = u
                children[u].append(v)
                bfs_nodes.append(v)
                q.append(v)
    flips = []
    def flip_node(v):
        assert v != 9
        # must be source or sink in cur
        outs = [cur[(v, nb)] for nb in adj[v]]
        assert all(outs) or not any(outs), f"Node {v} not source/sink: {outs}"
        for nb in adj[v]:
            cur[(v, nb)] = not cur[(v, nb)]
            cur[(nb, v)] = not cur[(nb, v)]
        flips.append(v)
    def set_edge(v, p, want_v_before_p):
        cdir = cur[(v, p)]
        if cdir == want_v_before_p:
            return
        for c in children[v]:
            set_edge(c, v, not cdir)
        flip_node(v)
        assert cur[(v, p)] == want_v_before_p
    for v in bfs_nodes:
        set_edge(v, parent[v], tgt[(v, parent[v])])
    assert all(cur[e] == tgt[e] for e in cur)
    return flips

def build_conjugator_matrices(n, st, flips):
    """From flips in ({1..8} union {10..n}), build g_8, g_L (on E_n) and g_8_E8 (on E8)."""
    I_n = np.array(sp.eye(n).tolist(), dtype=object)
    g8_n = I_n.copy()
    gL_n = I_n.copy()
    g8_8 = np.eye(8, dtype=np.int64)
    Sx = st['Sx']
    for v in flips:
        if 1 <= v <= 8:
            g8_n = Sx[v].dot(g8_n)
            g8_8 = S8[v] @ g8_8
        else:
            assert v >= 10
            gL_n = Sx[v].dot(gL_n)
    g_n = g8_n.dot(gL_n)
    return g_n, g8_n, gL_n, g8_8

def all_chain_orders(n, base_std=STD):
    """Generate all 2^(n-9) orientations of the link chain (9,10,...,n) with E8 fixed at base_std."""
    edges = [(9, 10)] + [(k, k + 1) for k in range(10, n)]
    out = {}
    for bits_c in itertools.product((0, 1), repeat=n - 9):
        # 0 means k before k+1; 1 means k+1 before k
        # build topological order of nodes {9..n} where 9 is fixed at the end of STD (node 0)
        # Wait: 0 is at the end of STD! Any node before 9 in link chain goes before STD?
        # Easier: general topological sort on full E_n with STD's internal edges + chain edges!
        e8_edges = [(STD[i], STD[i + 1]) for i in range(len(STD) - 1)]
        e8_edges = [(9 if u == 0 else u, 9 if v == 0 else v) for u, v in e8_edges]
        succ = defaultdict(list)
        indeg = {v: 0 for v in range(1, n + 1)}
        for u, v in e8_edges:
            succ[u].append(v); indeg[v] += 1
        for (u, v), b in zip(edges, bits_c):
            a, c = (u, v) if b == 0 else (v, u)
            succ[a].append(c); indeg[c] += 1
        ready = sorted(v for v in indeg if indeg[v] == 0)
        ord_ = []
        while ready:
            u = ready.pop(0)
            ord_.append(0 if u == 9 else u)
            for w in succ[u]:
                indeg[w] -= 1
                if indeg[w] == 0:
                    ready.append(w)
            ready.sort()
        assert len(ord_) == n
        tag = 'chain_' + ''.join(str(b) for b in bits_c)
        out[tag] = ord_
    return out

def make_orders_for_n(n):
    up = list(range(10, n + 1))
    dn = up[::-1]
    c_ord = STD + up
    ords = {
        'c': c_ord,
        'lit': list(range(n, 0, -1)),
        'bip': [1, 4, 6, 8] + [j for j in range(10, n + 1, 2)] + [2, 3, 5, 7] + [j for j in range(9, n + 1, 2)],
        'rev_all': list(reversed(c_ord)),
    }
    if n in (12, 13, 14):
        ords["c'"] = STD + dn
        ords['b'] = dn + STD
        ords['rev_std'] = list(reversed(STD)) + up
        # mixed E8 orientations (flip branch 1,2,3 or alternating)
        ords['mix1'] = [1, 2, 3, 4, 5, 6, 7, 8, 0] + up
        ords['mix2'] = [0, 8, 7, 6, 5, 4, 3, 2, 1] + up
    if n == 12:
        for tag, ord_ in all_chain_orders(12).items():
            ords[tag] = ord_
        # interleaved link reflections inside STD (keep 9 = 0 before 10 before 11 before 12)
        ords['interleave1'] = [4, 2, 3, 5, 1, 6, 7, 8, 0, 10, 11, 12]  # identical to c
        ords['interleave2'] = [4, 2, 3, 5, 10, 1, 6, 11, 7, 8, 12, 0]  # 10,11,12 before 0! (Wait: 10 commutes with 1..8, NOT 0!)
        # wait: interleave2 puts 10,11,12 before 0, which flips (9,10) unless 10 is after 0!
        # Put 10 after 0, and put 11,12 after 0 too? Wait: 0 is at the VERY END of STD! So to keep 0 before 10, 10 must be after 0.
        # Put 10,11,12 before 0,1..8? That flips (9,10). What commutes with 0..8 is 10..12? NO, 10..12 commute with 1..8, NOT with 0 (=9)!
        # So moving 11,12 into STD while keeping 0 before 10 before 11: nope, 0 is at end of STD.
        # Instead take STD with 0 moved earlier (say standard with 0 at start? No, that flips (8,0)).
        # In c', 12,11,10 are before? No, in b = [12,11,10] + STD, 12->11->10->9->8.
        # Interleave 10,11,12 inside STD in order 0..: take a valid E8+links order where 11,12 commute with 1..8!
        ords['interleave_b'] = [4, 12, 2, 3, 11, 5, 1, 10, 6, 7, 8, 0]  # same orientation as b!
    if n in (13, 14):
        ords['chain_alt'] = None
        # Build alternating link chain with STD: 0 before 10, 11 before 10, 11 before 12, ...
        alt = [11] + STD + [10]
        for k in range(12, n + 1):
            if k % 2 == 0:
                alt = alt + [k]
            else:
                alt = [k] + alt
        ords['chain_alt'] = alt
    return ords

t0 = time.time()
say('Run 1999 (Lead A): exact arithmetic in integers, Q(lambda_n), Z[x], Fractions.')
say('=' * 100)

# ================================================================== PART 1: Reflection orders & W(E8) x W(A_{n-9}) conjugacy
say('PART 1 (A3): REFLECTION ORDERS AND W(E8) x W(A_{n-9}) CONJUGACY')
say('-' * 100)

DATA_C = {}
PART1_REC = {}
ec_ref = [r for r in R if tk[r].kind == 'e^c']

for n in (12, 13, 14, 18, 25, 38):
    st = storey(n)
    ords = make_orders_for_n(n)
    Xc = compute(n, 'c', ords['c'], st)
    DATA_C[n] = Xc
    T_c = Xc['T']
    # Build reversal R in E8 (needed for y_sym check; independent of n, built below too, let's build R_map once)
    if n == 12:
        bmap = {tuple(bits[r]): r for r in R}
        R_map = {}
        for r in R:
            h = tuple(bits[r][(1 - t) % 30] for t in range(30))
            R_map[r] = bmap[h]
        # Reconstruct 8x8 matrix R_mat
        simp_idx = [tuple(1 if j == i else 0 for j in range(8)) for i in range(8)]
        R_mat = np.column_stack([np.array(R_map[e], dtype=np.int64) for e in simp_idx])
        assert all(act8(R_mat, r) == R_map[r] for r in R)

    say(f'\nStorey E{n} (lambda = {nf(Xc["lam"], 15)}, Salem degree {Xc["d"]}, cyclotomic {Xc["cycl"]}):')
    for name, ord_ in ords.items():
        if ord_ is None:
            continue
        flips = find_conjugator_flips(n, ords['c'], ord_)
        g_n, g8_n, gL_n, g8_8 = build_conjugator_matrices(n, st, flips)
        T_ord = st['word'](ord_)
        # Verify exact conjugacy T_ord == g_n * T_c * g_n^-1  <=> T_ord * g_n == g_n * T_c
        conj_ok = bool((T_ord.dot(g_n) == g_n.dot(T_c)).all())
        assert conj_ok, f'Conjugacy failed at E{n} {name}'
        # Check g8_n fixes links (coords 8..n-1) and gL_n fixes E8 (coords 0..7)
        I_n = np.array(sp.eye(n).tolist(), dtype=object)
        # Note: in our basis, coords 0..7 are E8 simple roots and 8..n-1 are null links n_1..n_k!
        # Wait: s_1..s_8 act on n_1..n_k as identity because <n_j, alpha_i> = 0 for i=1..8!
        # What about s_10..s_n on E8? Since <alpha_i, alpha_m> = 0 for i <= 8, m >= 10, s_10..s_n fix E8!
        g8_fixes_links = bool((g8_n[8:, :] == I_n[8:, :]).all() and (g8_n[:8, 8:] == 0).all())
        gL_fixes_e8 = bool((gL_n[:, :8] == I_n[:, :8]).all())
        assert g8_fixes_links and gL_fixes_e8

        if name == 'c':
            continue
        Xo = compute(n, name, ord_, st, base_an=Xc['an'])
        g8_inv = np.rint(np.linalg.inv(g8_8)).astype(np.int64)
        # Check exact root-by-root transformation by g8_8!
        mu2_match = all(Xo['q'][r] == Xc['q'][act8(g8_inv, r)] for r in R)
        # Check exact k+ ratio invariance: num_o(a) * num_c(g8^-1 b) == num_o(b) * num_c(g8^-1 a) in Q(lambda)
        r0 = R[0]; r0p = act8(g8_inv, r0)
        F = Xc['F']
        kp_ratio_match = all(F.mul(Xo['num'][r], Xc['num'][r0p]) == F.mul(Xo['num'][r0], Xc['num'][act8(g8_inv, r)]) for r in R)
        # Check y_sym invariance: with R_o = g8 R g8^-1, y_sym_o(a) = (y_o(a) - y_o(R_o a))/2 == y_sym_c(g8^-1 a)
        # Exact check: num_o(a) * snum_o(R_o a) * snum_c(g8^-1 a) * num_c(R (g8^-1 a))?
        # Even stronger: exact_turns ratio of y_o(a) - y_c(g8^-1 a) is ONE constant across all 240 roots!
        lhs0 = F.mul(Xo['num'][r0], Xc['snum'][r0p])
        rhs0 = F.mul(Xo['snum'][r0], Xc['num'][r0p])
        # Check cross-multiplication: k+_o(a) / k-_o(a) = c_const * k+_c(g8^-1 a) / k-_c(g8^-1 a)
        # i.e. num_o(a) * snum_c(g8^-1 a) * (snum_o(r0) * num_c(g8^-1 r0)) == snum_o(a) * num_c(g8^-1 a) * (num_o(r0) * snum_c(g8^-1 r0))
        const_ok = True
        for r in R:
            rp = act8(g8_inv, r)
            A1 = F.mul(F.mul(Xo['num'][r], Xc['snum'][rp]), rhs0)
            A2 = F.mul(F.mul(Xo['snum'][r], Xc['num'][rp]), lhs0)
            if A1 != A2 and A1 != [-v for v in A2]:
                const_ok = False
                break
        # Specifically for y_sym: check in Q(lambda) that (k+_o(a)/k-_o(a)) / (k+_o(R_o a)/k-_o(R_o a)) == (k+_c(a')/k-_c(a')) / (k+_c(R a')/k-_c(R a'))
        # Wait: since k+_o(a)/k-_o(a) = const * k+_c(a')/k-_c(a'), dividing a by R_o a cancels const! So y_sym is AUTOMATICALLY identical!
        # Also verify e^c ladder in g8-transformed tick labels:
        ec_img = sorted([act8(g8_8, r) for r in ec_ref if sto(r) >= 4], key=lambda rr: sto(act8(g8_inv, rr)))
        # Wait: pick the 5 positive e^c roots (e.g. one sign)
        ec_pos = sorted([r for r in ec_ref if r[0] > 0 or (r[0] == 0 and sum(r) > 0)], key=sto)
        ec_5 = sorted(ec_ref, key=sto)
        assert len(ec_5) == 5
        ec_5_img = [act8(g8_8, r) for r in ec_5]
        ec_turns = [exact_turns(Xo, ec_5_img[i], ec_5_img[0]) for i in range(5)]
        ec_mu2_const = len({tuple(Xo['q'][r]) for r in ec_5_img}) == 1
        g8_is_id = bool((g8_8 == np.eye(8, dtype=np.int64)).all())
        say(f'  order {name:12s}: flips(8/L)={sum(1 for v in flips if v<=8):2d}/{sum(1 for v in flips if v>=10):3d}, g8==I: {str(g8_is_id):5s}, '
            f'mu2(g8^-1 a) exact: {mu2_match}, k+ ratio exact: {kp_ratio_match}, y_sym exact: {const_ok}, '
            f'e^c(g8) turns={ [None if t is None else str(Fr(t,2)) for t in ec_turns] } (1 mu2: {ec_mu2_const})')
        if n == 12:
            PART1_REC[name] = dict(flips_8=sum(1 for v in flips if v<=8), flips_L=sum(1 for v in flips if v>=10),
                                   g8_is_id=g8_is_id, mu2_match=mu2_match, kp_ratio_match=kp_ratio_match, y_sym_match=const_ok)

# Check all 256 orientations of E9 (pure E8): which g_8 preserve older labels / D5?
say('\nAll 256 E9 orientations (pure E8 conjugators g_8 from STD, never flipping node 9):')
orders_256 = Tk.all_orders()
d5_roots = {r for r in R if inner(r, [0,0,0,0,0,0,1,0]) == 0 and inner(r, [0,0,0,0,0,0,0,1]) == 0 and inner(r, THETA) == 0}
assert len(d5_roots) == 40
old_partition = {r: (old[r].kind, str(old[r].colour), str(old[r].T3), old[r].generation) for r in matter}
copy_sets = {g: {r for r in matter if old[r].generation == g} for g in (1, 2, 3, 4)}
pres_d5 = 0; pres_copies_exact = 0; pres_copies_perm = 0; pres_full_old = 0; id_count = 0
for ord8 in orders_256:
    fl8 = find_conjugator_flips(9, STD, list(ord8))
    assert all(1 <= v <= 8 for v in fl8)
    g8 = np.eye(8, dtype=np.int64)
    for v in fl8:
        g8 = S8[v] @ g8
    if (g8 == np.eye(8, dtype=np.int64)).all():
        id_count += 1
    if {act8(g8, r) for r in d5_roots} == d5_roots:
        pres_d5 += 1
    img_copies = [{act8(g8, r) for r in copy_sets[g]} for g in (1, 2, 3, 4)]
    if img_copies == [copy_sets[g] for g in (1, 2, 3, 4)]:
        pres_copies_exact += 1
    if set(map(frozenset, img_copies)) == set(map(frozenset, [copy_sets[g] for g in (1, 2, 3, 4)])):
        pres_copies_perm += 1
    if all(old_partition.get(act8(g8, r)) == old_partition[r] for r in matter):
        pres_full_old += 1

say(f'  Of 256 E9 orientations: g8=I on {id_count}; stabilize D5 (40 roots): {pres_d5}; '
    f'preserve copy sets 1..4 exactly: {pres_copies_exact}; permute copy sets: {pres_copies_perm}; preserve full older labels: {pres_full_old}')
OUT['part1'] = dict(E12_orders=PART1_REC, E9_256_preserve=dict(id=id_count, d5=pres_d5, copies_exact=pres_copies_exact, copies_perm=pres_copies_perm, full_old=pres_full_old))

# ================================================================== PART 2: mu^2 vs E12 frame m^2 & storey scan
say('\n' + '=' * 100)
say('PART 2 (A2): mu^2 vs E12 FRAME m^2 = (3/4)T^2 - |s|^2, AND STOREY SCAN n = 12..38')
say('-' * 100)

X12 = DATA_C[12]
frames = {r: Fm.frame(r) for r in R}
Ts = {r: Fm.own_time(frames[r]) for r in R}
m2_fr = {r: -Fm.interval(frames[r]) for r in R}  # > 0 is time-like!
s2_fr = {r: sum((Fr(f) - Fr(Ts[r], 4))**2 for f in frames[r]) for r in R}

def check_fn(rootset, key_fn, val_fn):
    d = defaultdict(set)
    for r in rootset:
        d[key_fn(r)].add(val_fn(r))
    n_classes = len(d)
    n_single = sum(1 for v in d.values() if len(v) == 1)
    return n_classes, n_single, all(len(v) == 1 for v in d.values())

q12_key = lambda r: tuple(X12['q'][r])
say('Note on sign conventions: for mu^2 = 2 k+ k- <u+,u->, mu^2 < 0 is time-like (signature (n-1, 1));')
say('for E12 frame m^2 = T^2 - sum f_i^2 = -<v,v>, m^2 > 0 is time-like.')
for label, rset in (('All 240 roots', R), ('128 matter roots', matter)):
    say(f'\n{label}:')
    for fname, kfn in (('m^2_frame', lambda r: m2_fr[r]),
                       ('T (own time)', lambda r: Ts[r]),
                       ('(T, |s|^2)', lambda r: (Ts[r], s2_fr[r])),
                       ('full frame (f0,f1,f2,f3)', lambda r: frames[r])):
        nc, ns, ok = check_fn(rset, kfn, q12_key)
        say(f'  mu^2 is a function of {fname:24s}: {str(ok):5s} ({ns}/{nc} classes have single mu^2)')
    for fname, vfn in (('m^2_frame', lambda r: m2_fr[r]), ('T', lambda r: Ts[r])):
        nc, ns, ok = check_fn(rset, q12_key, vfn)
        say(f'  {fname:10s} is a function of mu^2      : {str(ok):5s} ({ns}/{nc} mu^2 values have single {fname})')
    # Confusion table
    conf = Counter()
    for r in rset:
        ms = 'mu2<0(TL)' if X12['mu2'][r] < 0 else 'mu2>0(SL)'
        fs = 'm2>0(TL)' if m2_fr[r] > 0 else ('m2=0(null)' if m2_fr[r] == 0 and any(frames[r]) else ('f=0(zero)' if not any(frames[r]) else 'm2<0(SL)'))
        conf[(ms, fs)] += 1
    say(f'  Sign confusion (mu^2 vs frame m^2): {dict(sorted(conf.items()))}')

say('\nStorey scan (order c, n = 12, 13, 14, 18, 25, 38):')
say('  storey | distinct | TL (mu2<0) | SL (mu2>0) | min mu^2    | max mu^2    | y width (turns)')
storey_table = {}
for n in (12, 13, 14, 18, 25, 38):
    Xn = DATA_C[n]
    vals = sorted({tuple(Xn['q'][r]): Xn['mu2'][r] for r in R}.values())
    tl = sum(1 for r in R if Xn['mu2'][r] < 0)
    sl = sum(1 for r in R if Xn['mu2'][r] > 0)
    zr = sum(1 for r in R if not any(Xn['q'][r]))
    assert zr == 0 and tl + sl == 240
    ys = sorted(Xn['y'].values())
    yw = (ys[-1] - ys[0]) / mp.log(Xn['lam'])
    say(f'  E{n:2d}    | {len(vals):8d} | {tl:10d} | {sl:10d} | {nf(vals[0],8):11s} | {nf(vals[-1],8):11s} | {nf(yw, 8)}')
    storey_table[n] = dict(distinct=len(vals), tl=tl, sl=sl, min=nf(vals[0], 10), max=nf(vals[-1], 10), yw=nf(yw, 8))

# Check whether any individual root flips sign of mu^2 across the 6 storeys
flips_sign = []
for r in R:
    signs = {n: (-1 if DATA_C[n]['mu2'][r] < 0 else 1) for n in (12, 13, 14, 18, 25, 38)}
    if len(set(signs.values())) > 1:
        flips_sign.append((r, sto(r), signs))
say(f'\nRoots that flip sign of mu^2 across n in (12,13,14,18,25,38): {len(flips_sign)} of 240')
if flips_sign:
    for r, sr, sg in flips_sign[:10]:
        say(f'  root {r} (storey {sr}): {sg}')

# Breakdown by root storey 1..8 at E12 and E38
say('\nBreakdown of mu^2 sign by root storey s = 1..8 (E12 vs E38):')
for s in range(1, 9):
    rs = [r for r in R if sto(r) == s]
    tl12 = sum(1 for r in rs if DATA_C[12]['mu2'][r] < 0)
    tl38 = sum(1 for r in rs if DATA_C[38]['mu2'][r] < 0)
    say(f'  root storey {s} ({len(rs):3d} roots): E12 TL/SL = {tl12}/{len(rs)-tl12} ; E38 TL/SL = {tl38}/{len(rs)-tl38}')

OUT['part2'] = dict(storey_table=storey_table, sign_flips=len(flips_sign))

# ================================================================== PART 3: Identifying R in W(E8)
say('\n' + '=' * 100)
say('PART 3 (A4): IDENTIFYING THE REVERSAL R IN W(E8)')
say('-' * 100)

R_sp = sp.Matrix(R_mat.tolist())
C8_sp = sp.Matrix(C8.tolist())
W_sp = sp.Matrix(W.tolist())
C4_sp = sp.Matrix(C4.tolist())
I8_sp = sp.eye(8)

assert R_sp.T * C8_sp * R_sp == C8_sp
assert R_sp * R_sp == I8_sp
detR = int(R_sp.det())
trR = int(R_sp.trace())
dim_plus = len((R_sp - I8_sp).nullspace())
dim_minus = len((R_sp + I8_sp).nullspace())
RWR_eq_Winv = (R_sp * W_sp * R_sp == W_sp.inv())
R_theta = tuple(int(v) for v in R_mat @ np.array(THETA, dtype=np.int64))
Winv_theta = tuple(int(v) for v in np.array(W_sp.inv().tolist(), dtype=np.int64) @ np.array(THETA, dtype=np.int64))
RC4R_eq_C4 = (R_sp * C4_sp * R_sp == C4_sp)
RC4R_eq_C4inv = (R_sp * C4_sp * R_sp == C4_sp.inv())

say(f'R (s=1, eps=+1): 8x8 integer matrix, R^2 = I, R^T C8 R = C8')
say(f'  det(R) = {detR}, tr(R) = {trR}, dim(V_+) = {dim_plus}, dim(V_-) = {dim_minus}')
say(f'  R W R = W^-1 : {RWR_eq_Winv}')
say(f'  R(theta) = {R_theta} ; W^-1(theta) = {Winv_theta} ; R(theta) == W^-1(theta): {R_theta == Winv_theta} ; == -W^-1(theta): {R_theta == neg(Winv_theta)}')
say(f'  R C4 R == C4 : {RC4R_eq_C4} ; R C4 R == C4^-1 : {RC4R_eq_C4inv}')
say('  R matrix (columns = R(alpha_1)..R(alpha_8)):')
for row in R_mat.tolist():
    say('   ', row)

# Fixed and anti-fixed root subsystems
R_plus = [r for r in R if R_map[r] == r]
R_minus = [r for r in R if R_map[r] == neg(r)]
def subsystem_info(rlist):
    pos = [r for r in rlist if next(v for v in r if v != 0) > 0]
    gram = [[inner(a, b) for b in pos] for a in pos]
    return pos, gram
pos_p, gram_p = subsystem_info(R_plus)
pos_m, gram_m = subsystem_info(R_minus)
say(f'  R_plus (R a = a, {len(R_plus)} roots): positive roots {pos_p}')
say(f'    Gram of positive roots: {gram_p}')
say(f'  R_minus (R a = -a, {len(R_minus)} roots): positive roots {pos_m}')
say(f'    Gram of positive roots: {gram_m}')

# Action of R on the 5 places {1, 2, 3, 4, X} and comparison with CRY-1742 (1 4)(2 3)
say('  Action on the 5 places (1,2,3,4,X = indices 0..4):')
# Test all 120 permutations of {0..4} on the 80 single-place roots (and all place sets)
single_place_roots = [r for r in R if places(r) is not None and len(places(r)) == 1]
pair_place_roots = [r for r in R if places(r) is not None and len(places(r)) == 2]
matching_perms = []
for perm in itertools.permutations(range(5)):
    if all(frozenset(perm[i] for i in places(r)) == places(R_map[r]) for r in single_place_roots + pair_place_roots):
        matching_perms.append(perm)
say(f'    single-place roots: {len(single_place_roots)}, pair-place roots: {len(pair_place_roots)}')
say(f'    exact place permutation(s) of (1,2,3,4,X) induced by R on all 200 placed roots: {[tuple(PN[p] for p in pm) for pm in matching_perms]}')
# Also check -R on place sets:
matching_perms_neg = []
for perm in itertools.permutations(range(5)):
    if all(frozenset(perm[i] for i in places(r)) == places(neg(R_map[r])) for r in single_place_roots + pair_place_roots):
        matching_perms_neg.append(perm)
say(f'    exact place permutation(s) induced by -R: {[tuple(PN[p] for p in pm) for pm in matching_perms_neg]}')
# Check e^c place mapping explicitly
for r in sorted([rr for rr in R if tk[rr].kind == 'e^c' and X12['kp'][rr] > 0], key=sto):
    say(f'    e^c storey {sto(r)} place {pn(places(r))} -> R(a) storey {sto(R_map[r])} place {pn(places(R_map[r]))} kind {tk[R_map[r]].kind}')

# Action on E12 frames Fm.frame(r)
frame_maps = {}
for name_sgn, fn in (('R', lambda r: R_map[r]), ('-R', lambda r: neg(R_map[r]))):
    # Check if frames[fn(r)] is a signed permutation of frames[r] across all 240 roots
    hits = []
    for perm in itertools.permutations(range(4)):
        for sgn in (1, -1):
            if all(frames[fn(r)] == tuple(sgn * frames[r][p] for p in perm) for r in R):
                hits.append((sgn, perm))
    say(f'  Action of {name_sgn:2s} on E12 frames (f0,f1,f2,f3): signed permutations matching all 240 roots: {hits}')
    # Also check T(R a) vs T(a) and m^2(R a) vs m^2(a)
    T_same = sum(1 for r in R if Ts[fn(r)] == Ts[r])
    T_opp = sum(1 for r in R if Ts[fn(r)] == -Ts[r])
    m2_same = sum(1 for r in R if m2_fr[fn(r)] == m2_fr[r])
    say(f'    {name_sgn:2s}: T unchanged on {T_same}/240, negated on {T_opp}/240 ; m^2_frame unchanged on {m2_same}/240')

# Compare R with g_8 for c_n -> c_n^-1 (rev_all)
say('\n  Comparing R with g_8 from c_n -> c_n^-1 (rev_all):')
for n in (12, 13, 14):
    st = storey(n)
    c_ord = STD + list(range(10, n + 1))
    rev_ord = list(reversed(c_ord))
    flips_rev = find_conjugator_flips(n, c_ord, rev_ord)
    g_n, g8_n, gL_n, g8_8 = build_conjugator_matrices(n, st, flips_rev)
    g8_inv_R = np.rint(np.linalg.inv(g8_8)).astype(np.int64) @ R_mat
    wk_hits = [(sgn, k) for k in range(30) for sgn in (1, -1) if (g8_inv_R == sgn * Wp[k]).all()]
    # Check g8^-1 R directly as R * W^k
    Rg8_hits = [(sgn, k) for k in range(30) for sgn in (1, -1) if (R_mat @ g8_8 == sgn * Wp[k]).all()]
    # Also check what g_n does to u_+ and u_-!
    # Wait: c_n^-1 has expanding eigenvalue lambda_n (same as c_n's contracting 1/lambda_n, inverted)!
    # In fact c_n(u_-) = lambda_n^-1 u_- => c_n^-1(u_-) = lambda_n u_-!
    # So u_+^{(c_n^-1)} is proportional to g_n(u_+^{(c_n)}), AND ALSO proportional to u_-^{(c_n)}!
    # Wait: compute g_n * u_+^{(c_n)} and compare with u_-^{(c_n)}!
    Xc = DATA_C[n]
    up_c = np.array([mp.mpf(v) for v in Xc['up']])
    um_c = np.array([mp.mpf(v) for v in Xc['um']])
    g_n_mp = np.array([[mp.mpf(int(g_n[i, j])) for j in range(n)] for i in range(n)])
    # Wait: g_n conjugates T_c to T_{c^-1} = T_c^-1: T_{c^-1} = g_n T_c g_n^-1.
    # So g_n(u_+) has eigenvalue lambda for T_c^-1, hence eigenvalue 1/lambda for T_c, so g_n(u_+) = alpha * u_-!
    g_up = g_n_mp @ up_c
    alpha = g_up[8] / um_c[8]
    err = max(abs(g_up[i] - alpha * um_c[i]) for i in range(n))
    # Let's see what alpha is in turns of lambda_n!
    alpha_turns = mp.log(abs(alpha)) / mp.log(Xc['lam'])
    # Also check g_n on n_1 = coordinate 8 (since coordinate 8 is link 1): g_L acts on links 8..n-1, check gL_n[8:, 8:]!
    say(f'    E{n}: g8^-1 R == sgn * W^k: {wk_hits} ; R g8 == sgn * W^k: {Rg8_hits} ; '
        f'g_n(u_+) = alpha * u_- with alpha = {nf(alpha, 10)} (|alpha| = lambda^{nf(alpha_turns, 6)}), max err = {nf(err, 3)}')
    # Check exact c_0 in k+(Ra) = c_0 k-(a) against alpha and W^k!
    Xrev = compute(n, 'rev_all', rev_ord, st, base_an=Xc['an'])
    # Since k+(Ra) = c_0 k-(a), what is c_0 in turns?
    c0_val = Xc['kp'][R_map[R[0]]] / Xc['km'][R[0]]
    c0_turns = mp.log(abs(c0_val)) / mp.log(Xc['lam'])
    say(f'      c_0 = k+(Ra)/k-(a) = {nf(c0_val, 10)} (= sgn * lambda^{nf(c0_turns, 6)}); note -(n-9) = {-(n-9)}')

OUT['part3'] = dict(det=detR, tr=trR, dim_plus=dim_plus, dim_minus=dim_minus, RWR_eq_Winv=RWR_eq_Winv,
                    R_theta_eq_Winv_theta=(R_theta == Winv_theta), RC4R_eq_C4=RC4R_eq_C4, RC4R_eq_C4inv=RC4R_eq_C4inv,
                    place_perms=[tuple(PN[p] for p in pm) for pm in matching_perms])

# ================================================================== PART 4: Half-turn ladder & universal whole/half-turn roots
say('\n' + '=' * 100)
say('PART 4: EXACT ALGEBRA OF THE HALF-TURN LADDER & UNIVERSAL WHOLE/HALF-TURN ROOTS')
say('-' * 100)

# 4a. Pure E8 check: R a = eps W^m a
orbit_match = {}
for r in R:
    hits = []
    for m in range(30):
        wm = act8(Wp[m], r)
        if R_map[r] == wm:
            hits.append((1, m))
        if R_map[r] == neg(wm):
            hits.append((-1, m))
    if hits:
        orbit_match[r] = hits

def bit_poly_z(r):
    g = [bits[r][t % 30] for t in range(1, 31)]
    return sp.Poly(sum(g[i] * x**(29 - i) for i in range(30)), x), g

say(f'Roots with R a = eps W^m a (pure E8, independent of n): {len(orbit_match)} of 240 roots')
multi = {r: h for r, h in orbit_match.items() if len(h) > 1}
say(f'  Roots with >1 (eps, m) hit: {len(multi)} (if 0, (eps, m) is unique per root)')

# Verify B_{Ra}(x) == x^29 B_a(1/x) identically in Z[x], and classify Z[x] palindrome/cut-gap/plastic properties
pal_info = {}       # r -> (eps, K) if x^K B_a(1/x) == eps B_a(x) in Z[x]
gap_roots = set()   # r where some (eps, m) in orbit_match has g_1..g_m == 0 or g_0..g_{-(29-m)} == 0
plastic_p = sp.Poly(x**3 - x - 1, x)
plastic_r = sp.Poly(x**3 + x**2 - 1, x)  # reciprocal of x^3 - x - 1
plastic_div = set()
rplastic_div = set()
b_rev_ok = True

for r in R:
    Pa, ga = bit_poly_z(r)
    PR, _ = bit_poly_z(R_map[r])
    P_rec29 = sp.Poly(sum(ga[i] * x**i for i in range(30)), x)
    if PR != P_rec29:
        b_rev_ok = False
    nz = [i for i, v in enumerate(ga) if v != 0]
    p_min = 29 - nz[-1]
    p_max = 29 - nz[0]
    K = p_min + p_max
    coeffs_pal = {K - (29 - i): ga[i] for i in range(30) if ga[i] != 0}
    coeffs_orig = {29 - i: ga[i] for i in range(30) if ga[i] != 0}
    if coeffs_pal == coeffs_orig:
        pal_info[r] = (1, K)
    elif coeffs_pal == {k: -v for k, v in coeffs_orig.items()}:
        pal_info[r] = (-1, K)
    for eps, m in orbit_match[r]:
        if all(ga[i] == 0 for i in range(m)) or all(ga[i] == 0 for i in range(m, 30)):
            gap_roots.add(r)
    if sp.rem(Pa, plastic_p) == 0:
        plastic_div.add(r)
    if sp.rem(Pa, plastic_r) == 0:
        rplastic_div.add(r)

say(f'  EXACT in Z[x]: B_{{Ra}}(x) == x^29 B_a(1/x) on all 240 roots: {b_rev_ok}')
say(f'  Z[x] palindromic/anti-palindromic B_a(x) (x^K B_a(1/x) = +-B_a(x)): {len(pal_info)}/240 roots')
say(f'  zero_gap roots (some R a = +-W^m a has zero wrap across cut): {len(gap_roots)}/240 (equals pal_info: {gap_roots == set(pal_info)})')
say(f'  (x^3 - x - 1) | B_a(x): {len(plastic_div)} roots ; (x^3 + x^2 - 1) | B_a(x): {len(rplastic_div)} roots ; overlap: {len(plastic_div & rplastic_div)}')

# Compare with exact whole/half-turn y_sym roots at n = 12, 13, 14, 18, 25, 38
for n in (12, 13, 14, 18, 25, 38):
    Xn = DATA_C[n]
    exact_roots = {}
    for r in R:
        t = exact_turns(Xn, r, R_map[r])
        if t is not None:
            exact_roots[r] = Fr(t, 4)  # y_sym = (y(a) - y(Ra))/2 in turns
    ex_set = set(exact_roots)
    pal_set = set(pal_info)
    pal_ok = pal_set.issubset(ex_set)
    pal_diffs = set()
    for r in pal_set:
        if r in exact_roots:
            eps_p, K = pal_info[r]
            pal_diffs.add(exact_roots[r] - Fr(K - 29, 2))
    extra_all = ex_set - pal_set
    say(f'  E{n:2d}: exact y_sym in Q(lambda) on {len(ex_set):3d}/240 roots | '
        f'pal_set ({len(pal_set)}) <= exact: {pal_ok} (y_sym - (K-29)/2 = {sorted(str(v) for v in pal_diffs)}) | '
        f'extra outside pal_set: {len(extra_all)} (in plastic/rplastic: {len(extra_all & (plastic_div | rplastic_div))})')
    if extra_all:
        cyc_extra = sorted(extra_all - (plastic_div | rplastic_div))
        say(f'    E{n} extras ({len(extra_all)}): y_sym={dict(sorted(Counter(str(exact_roots[r]) for r in extra_all).items()))}')
        if cyc_extra:
            say(f'    E{n} non-plastic extras ({len(cyc_extra)}):')
            if n == 12:
                z3 = sp.exp(2 * sp.pi * sp.I / 3)
                cyc_zero = [r for r in cyc_extra if sum(bits[r][t % 30] * (z3**(30 - t)) for t in range(1, 31)).simplify() == 0]
                say(f'      E12 where B_a(zeta_3) == 0: {len(cyc_zero)}/{len(cyc_extra)}')
            if n == 13:
                z8 = sp.exp(2 * sp.pi * sp.I / 8)
                p2_zero = [r for r in cyc_extra if sum(bits[r][t % 30] * ((-1)**(30 - t)) for t in range(1, 31)) == 0]
                p8_zero = [r for r in cyc_extra if sum(bits[r][t % 30] * (z8**(30 - t)) for t in range(1, 31)).simplify() == 0]
                say(f'      E13 where B_a(-1) == 0: {len(p2_zero)}/{len(cyc_extra)}, B_a(zeta_8) == 0: {len(p8_zero)}/{len(cyc_extra)}')

# 4b. The 6 half-turn ladder states in older labels: bit polynomials & ratios
say('\nSix half-turn ladder states in older labels (copies 1, 2, 3, 4):')
half_turn_keys = []
for key in sorted(BYOLD):
    rr = BYOLD[key]
    t12 = exact_turns(X12, rr[2], rr[1])
    t23 = exact_turns(X12, rr[3], rr[2])
    if t12 is not None and t12 == t23:
        half_turn_keys.append(key)

def bit_poly(r):
    g = [bits[r][t % 30] for t in range(1, 31)]
    return sp.Poly(sum(g[i] * x**(29 - i) for i in range(30)), x), g

lad_out = []
for key in half_turn_keys:
    rr = BYOLD[key]
    say(f'  State {key[0]} {key[1]} T3={key[2]}:')
    polys = {}
    for g_copy in (1, 2, 3, 4):
        r = rr[g_copy]
        P, gbits = bit_poly(r)
        polys[g_copy] = P
        orb_hit = orbit_match.get(r, None)
        ys12 = exact_turns(X12, r, R_map[r])
        ys12_str = str(Fr(ys12, 4)) if ys12 is not None else nf((X12['y'][r] - X12['y'][R_map[r]])/(2*mp.log(X12['lam'])), 6)
        fac = sp.factor(P.as_expr())
        # Check relation between copies 1->2, 2->3 in E8 (simple roots, reflections)
        say(f'    copy {g_copy} (sto {sto(r)}): R-orbit={orb_hit}, y_sym(E12)={ys12_str}, bits={"".join("+" if b==1 else "-" if b==-1 else "0" for b in gbits)}')
        say(f'      B(x) = {fac}')
    # Rational ratios B_2(x)/B_1(x) and B_3(x)/B_2(x)
    q12 = sp.cancel(polys[2].as_expr() / polys[1].as_expr())
    q23 = sp.cancel(polys[3].as_expr() / polys[2].as_expr())
    # Check rho(x) / rho(1/x)
    sym12 = sp.cancel(q12 / q12.subs(x, 1/x))
    sym23 = sp.cancel(q23 / q23.subs(x, 1/x))
    say(f'    B_2(x)/B_1(x) = {q12}  |  rho(x)/rho(1/x) = {sym12}')
    say(f'    B_3(x)/B_2(x) = {q23}  |  rho(x)/rho(1/x) = {sym23}')
    # Check E8 root differences and reflections between copies 1, 2, 3, 4
    r1, r2, r3, r4 = rr[1], rr[2], rr[3], rr[4]
    d12 = tuple(r2[i] - r1[i] for i in range(8))
    d23 = tuple(r3[i] - r2[i] for i in range(8))
    d34 = tuple(r4[i] - r3[i] for i in range(8))
    say(f'    E8 diffs: c2-c1={d12} (s7(c1)==c2: {act8(S8[7], r1)==r2}), c3-c2={d23} (s8(c2)==c3: {act8(S8[8], r2)==r3}), c4-c3={d34}')
    lad_out.append(dict(key=key, q12=str(q12), q23=str(q23), sym12=str(sym12), sym23=str(sym23)))

# 4c. Action of s_7, s_8, +alpha_7, +alpha_8, C4 on y across all 240 roots & 16 older states
say('\nAction of s_7, s_8, +alpha_7, +alpha_8, and C4 on y (in turns, exact in Q(lambda_n) at E12 & E13):')
e7 = tuple(1 if i == 6 else 0 for i in range(8))
e8 = tuple(1 if i == 7 else 0 for i in range(8))
for n in (12, 13):
    Xn = DATA_C[n]
    say(f'  Storey E{n}:')
    for op_name, fn in (('s_7(a)', lambda a: act8(S8[7], a)),
                        ('s_8(a)', lambda a: act8(S8[8], a)),
                        ('a + alpha_7 (when root)', lambda a: tuple(a[i]+e7[i] for i in range(8)) if tuple(a[i]+e7[i] for i in range(8)) in Rs else None),
                        ('a + alpha_8 (when root)', lambda a: tuple(a[i]+e8[i] for i in range(8)) if tuple(a[i]+e8[i] for i in range(8)) in Rs else None),
                        ('C4(a)', lambda a: act8(C4, a))):
        cnt = Counter()
        nonex = 0
        tot = 0
        for r in R:
            img = fn(r)
            if img is None:
                continue
            tot += 1
            t = exact_turns(Xn, img, r)
            if t is not None:
                cnt[str(Fr(t, 2))] += 1
            else:
                nonex += 1
        say(f'    {op_name:26s} ({tot:3d} roots): exact dy={dict(sorted(cnt.items()))}, non-exact={nonex}')

# Check all 16 older states: how copy 1 -> copy 2 -> copy 3 -> copy 4 relate under s_7, s_8, +alpha_7, +alpha_8
say('\nAll 16 older states: how copy 1->2->3 relate by E8 diffs and y steps at E12:')
for key in sorted(BYOLD):
    rr = BYOLD[key]
    r1, r2, r3, r4 = rr[1], rr[2], rr[3], rr[4]
    s7_12 = (act8(S8[7], r1) == r2)
    s8_23 = (act8(S8[8], r2) == r3)
    d12 = tuple(r2[i] - r1[i] for i in range(8))
    d23 = tuple(r3[i] - r2[i] for i in range(8))
    t12 = exact_turns(X12, r2, r1)
    t23 = exact_turns(X12, r3, r2)
    t34 = exact_turns(X12, r4, r3)
    in123 = all(rr[k] in orbit_match for k in (1, 2, 3))
    say(f'  {key[0]:4s} {key[1]:9s} {key[2]:4s}: s7(1)=2:{str(s7_12):5s} s8(2)=3:{str(s8_23):5s} | '
        f'dy=({str(Fr(t12,2)) if t12 is not None else nf((X12["y"][r2]-X12["y"][r1])/mp.log(X12["lam"]),4):>5s}, '
        f'{str(Fr(t23,2)) if t23 is not None else nf((X12["y"][r3]-X12["y"][r2])/mp.log(X12["lam"]),4):>5s}, '
        f'{str(Fr(t34,2)) if t34 is not None else nf((X12["y"][r4]-X12["y"][r3])/mp.log(X12["lam"]),4):>5s}) | '
        f'c1..3 in R-orbit:{in123}')

OUT['part4'] = dict(R_orbit_count=len(orbit_match), ladder_ratios=lad_out)
say(f'\nDone in {time.time() - t0:.2f} s.')

with open(os.path.join(HERE, 'out.txt'), 'w') as f:
    f.write('\n'.join(LOG) + '\n')
with open(os.path.join(HERE, 'results.json'), 'w') as f:
    json.dump(OUT, f, indent=2)
