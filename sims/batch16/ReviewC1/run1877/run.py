#!/usr/bin/env python3
"""Run 1877: what the tower above E8 offers.  E_n (n = 8..38), the full turn C_n (a Salem number from E10), E13 as five and five,
the eigenvectors of the stretching turn as ladders, polynomial values and traces; then (stage 'fetch') a guide-only comparison with measured ratios.
Exact integers / Fractions / sympy; mpmath 50 digits for eigenvalues.  Writes only inside sims/run1877.  No Lean.
usage: run.py compute   |   run.py fetch"""
import sys, json, itertools, collections, random, math, subprocess
sys.dont_write_bytecode = True
sys.path.insert(0, '<local-path>'); sys.path.insert(0, '<local-path>')
import numpy as np, sympy as sp, mpmath as mp
from fractions import Fraction as Fr
from pathlib import Path
from sympy.polys.matrices import DomainMatrix
D = Path(__file__).resolve().parent
mp.mp.dps = 50
STAGE = sys.argv[1] if len(sys.argv) > 1 else 'compute'
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
X = sp.Symbol('x')

# ---------------------------------------------------------------- E_n from the diagram (Bourbaki; arms 2, 3, n-3 at the hub 4)
def cart(n):
    G = 2 * np.eye(n, dtype=np.int64)
    for a, b in [(1, 3), (3, 4), (2, 4)] + [(k, k + 1) for k in range(4, n)]: G[a - 1, b - 1] = G[b - 1, a - 1] = -1
    return G
def Sm(G, i):
    M = np.eye(len(G), dtype=np.int64); M[i - 1, :] -= G[i - 1]; return M
def wordM(G, ws):          # ws applied first to last
    M = np.eye(len(G), dtype=np.int64)
    for k in ws: M = Sm(G, k) @ M
    return M
def mord(M, cap=100000):
    P = M.copy(); k = 1; I = np.eye(len(M), dtype=np.int64)
    while not (P == I).all():
        P = P @ M; k += 1
        if k > cap: return None
    return k
def hubless(n): return [2, 3, 5, 1] + list(range(6, n + 1))      # product of the Coxeter elements of the three arms (hub 4 left out)
def outward(n): return [4, 2, 3, 5, 1] + list(range(6, n + 1))   # sequential full turn
def bip_classes(n):
    G = cart(n); dist = {4: 0}; fr = [4]
    while fr:
        nx = []
        for u in fr:
            for v in range(1, n + 1):
                if v != u and G[u - 1, v - 1] == -1 and v not in dist: dist[v] = dist[u] + 1; nx.append(v)
        fr = nx
    return [k for k in range(1, n + 1) if dist[k] % 2 == 0], [k for k in range(1, n + 1) if dist[k] % 2 == 1]
def bip(n):
    G = cart(n); A, B = bip_classes(n); return wordM(G, B) @ wordM(G, A)     # G F: first A then B
def charpoly_int(M):
    dm = DomainMatrix.from_Matrix(sp.Matrix(M.tolist())).convert_to(sp.ZZ)
    return sp.Poly([int(c) for c in dm.charpoly()], X)
def closed_form(n):       # (x - 1) P_n = x^(n-2)(x^3 - x - 1) + (x^3 + x^2 - 1)
    num = sp.Poly(X**(n - 2) * (X**3 - X - 1) + (X**3 + X**2 - 1), X)
    q, r = sp.div(num, sp.Poly(X - 1, X)); assert r.is_zero; return q
def cyclo_name(f):
    d = f.degree()
    for m in range(1, 400):
        if sp.totient(m) == d and sp.Poly(sp.cyclotomic_poly(m, X), X) == f: return m
    return None
def split_factors(P):
    cyc = []; sal = []
    for f, m in sp.factor_list(P.as_expr())[1]:
        f = sp.Poly(f, X); c = cyclo_name(f)
        if c is not None: cyc.append((c, m))
        else: sal.append((f, m))
    return sorted(cyc), sal
def rho_of(f):
    co = [mp.mpf(int(c)) for c in f.all_coeffs()]
    r = mp.polyroots(co, maxsteps=500, extraprec=400)
    return max([x.real for x in r if abs(x.imag) < mp.mpf(10)**-30])
def cyc_str(cyc): return " ".join(f"Phi{m}" + (f"^{k}" if k > 1 else "") for m, k in cyc) or "-"

PLASTIC = mp.findroot(lambda x: x**3 - x - 1, mp.mpf('1.3247'))
NLIST = list(range(8, 25)) + [33, 38]

def part_table():
    say("=" * 70); say("PART 1. The table up the tower: E_n = T_(2,3,n-3); H_n hub-less turn; C_n full turn (sequential and bipartite orders)")
    say(f"plastic number (real root of x^3 - x - 1), 40 digits: {mp.nstr(PLASTIC, 40)}")
    tab = {}
    for n in NLIST:
        G = cart(n); Hm = wordM(G, hubless(n)); oH = mord(Hm); assert oH == math.lcm(2, 3, n - 3), (n, oH)
        C = wordM(G, outward(n)); Cb = bip(n)
        P = charpoly_int(C); Pb = charpoly_int(Cb); Pc = closed_form(n)
        ok_closed = (P == Pc); ok_bip = (Pb == Pc)
        ev = np.linalg.eigvalsh(G.astype(float)); sig = (int((ev > 1e-9).sum()), int((ev < -1e-9).sum()))
        fixd = sp.Matrix((Hm - np.eye(n, dtype=np.int64)).tolist()).nullspace()
        fx = []
        for v in fixd:
            den = sp.ilcm(*[sp.Rational(t).q for t in v]); w = [int(t * den) for t in v]; g = int(np.gcd.reduce(w)); w = [t // g for t in w]
            fx.append((w, int(np.array(w) @ G @ np.array(w))))
        cyc, sal = split_factors(P)
        sal_deg = [(f.degree(), m) for f, m in sal]
        rho = rho_of(sal[0][0]) if sal else mp.mpf(1)
        say(f"E{n}: sig {sig}; order H_n {oH} (= lcm(2,3,{n-3})); ring {n-3} = 5 + {n-8}; det Gram {int(round(np.linalg.det(G)))}; closed form holds: sequential {ok_closed}, bipartite {ok_bip}")
        say(f"     charpoly C_n = {cyc_str(cyc)} | Salem-type factors (degree, mult) {sal_deg}; rho_n = {mp.nstr(rho, 30)}; rho - plastic = {mp.nstr(rho - PLASTIC, 6)}; fixed space of H_n dim {len(fx)} {[('norm', f[1]) for f in fx][:2]}" + (f", vector {fx[0][0]}" if len(fx) == 1 and n <= 13 else ""))
        tab[n] = dict(order_H=oH, ring=n - 3, sig=list(sig), closed=bool(ok_closed), bip=bool(ok_bip), cyc=cyc, salem_deg=sal_deg,
                      rho=mp.nstr(rho, 32), fixed_norms=[f[1] for f in fx], det=int(round(np.linalg.det(G))), salem=str(sal[0][0].as_expr()) if sal else None)
    RES['table'] = tab
    # which n have H_n of order 30 / small
    orders = {n: math.lcm(2, 3, n - 3) for n in range(8, 61)}
    say("n in 8..60 with order(H_n) = 30:", [n for n, o in orders.items() if o == 30], "; with order <= 24:", [(n, o) for n, o in orders.items() if o <= 24])
    # growth of rho_n towards the plastic number: rho_n - P ~ -c P^-n
    d = {}
    for n in range(10, 25): d[n] = mp.mpf(tab[n]['rho']) - PLASTIC
    say("rho_n - plastic for n = 10..24 and the ratio of successive differences (expect -> 1/plastic = %s):" % mp.nstr(1 / PLASTIC, 8),
        [(n, mp.nstr(d[n], 5), mp.nstr(d[n + 1] / d[n], 6)) for n in range(10, 24)][:6], "...")
    say("rho_n monotone increasing for n = 10..24, 33, 38:", all(mp.mpf(tab[a]['rho']) < mp.mpf(tab[b]['rho']) for a, b in zip(NLIST[2:], NLIST[3:])), "; rho_38 =", tab[38]['rho'])

# ---------------------------------------------------------------- objects of the long arm and the splitting E8 + links
def eps_vectors(n):
    """the n-3 objects of the arm's A_(n-4) (nodes 5..n) in simple-root coordinates (Fractions): orbit of -w1, eps_(a+1) - eps_a = alpha_(4+a)"""
    m = n - 4; G = cart(n)
    A = sp.Matrix(G[4:, 4:].tolist()); inv = A.inv()
    E = []
    e0 = [Fr(0)] * 4 + [Fr(-int(inv[0, j].p), int(inv[0, j].q)) for j in range(m)]
    E.append(e0)
    for a in range(1, m + 1):
        e = E[-1][:]; e[3 + a] += 1; E.append(e)
    return E
def ip(G, u, v): return sum(Fr(int(G[i, j])) * u[i] * v[j] for i in range(len(u)) for j in range(len(v)) if G[i, j] != 0)
THETA = [2, 3, 4, 6, 5, 4, 3, 2]
def link(n, j):           # n_j = -(theta + beta_j), beta_j = alpha_9 + .. + alpha_(8+j): coordinates in simple roots of E_n
    v = [0] * n
    for i in range(8): v[i] = -THETA[i]
    for k in range(9, 9 + j): v[k - 1] = -1
    return v
def split_basis(n):       # columns: alpha_1..alpha_8, n_1..n_(n-8)
    cols = [[1 if i == k else 0 for i in range(n)] for k in range(8)] + [link(n, j) for j in range(1, n - 7)]
    return sp.Matrix(cols).T
def fstr(x): return str(x)

def part_e13(n=13):
    say("=" * 70); say(f"PART 2. E{n}: the arm's {n-3} objects as five and {n-8}; the splitting E8 + links; H_{n}")
    G = cart(n); E = eps_vectors(n); m = n - 3
    gram_ok = all(ip(G, E[a], E[b]) == (1 if a == b else 0) - Fr(1, m) for a in range(m) for b in range(m))
    say(f"objects eps_1..eps_{m}: Gram delta_ab - 1/{m}: {gram_ok}")
    nl = [link(n, j) for j in range(1, n - 7)]
    gl = [[int(np.array(a) @ G @ np.array(b)) for b in nl] for a in nl]
    say(f"links n_j = -(theta + alpha_9 + .. + alpha_(8+j)), j = 1..{n-8}: Gram", gl, "; each orthogonal to E8 (alpha_1..alpha_8):", all((G[:8] @ np.array(v) == 0).all() for v in nl))
    B = split_basis(n); Bi = B.inv()
    dec = []
    for a in range(m):
        c = Bi * sp.Matrix([sp.Rational(x.numerator, x.denominator) for x in E[a]]); dec.append([sp.Rational(t) for t in c])
    say("  eps_a = e8-part (simple-root coordinates, over alpha_1..alpha_8)  +  sum_j l_j n_j:")
    for a in range(m):
        say(f"   eps_{a+1}: E8 part {[str(t) for t in dec[a][:8]]}  links {[str(t) for t in dec[a][8:]]}")
    link5 = [tuple(dec[a][8:]) for a in range(5)]; e8d = [tuple(dec[a][:8]) for a in range(5, m)]
    say("  the five E8 objects share one link part:", len(set(link5)) == 1, "; the displaced ones share one E8 part:", len(set(e8d)) == 1)
    # displaced = (eps_5 - theta) - n_k
    ok = True
    for k in range(1, n - 7):
        lhs = sp.Matrix([sp.Rational(x.numerator, x.denominator) for x in E[4 + k]])
        rhs = sp.Matrix([sp.Rational(x.numerator, x.denominator) for x in E[4]]) - sp.Matrix(THETA + [0] * (n - 8)) - sp.Matrix(nl[k - 1])
        ok &= (lhs == rhs)
    say(f"  eps_(5+k) = (eps_5 - theta) - n_k for k = 1..{n-8}: {ok}")
    # Gram of the two parts
    Ge = sp.Matrix(5, 5, lambda i, j: sum(Fr(int(G[p, q])) * Fr(int(dec[i][p].p), int(dec[i][p].q)) * Fr(int(dec[j][q].p), int(dec[j][q].q)) for p in range(8) for q in range(8)))
    say("  Gram of the E8 parts of the five E8 objects (5x5):", [[str(Ge[i, j]) for j in range(5)] for i in range(5)])
    say("  squared length of the E8 part of eps_5 - theta (the common E8 part of the displaced objects):", str(sum(Fr(int(G[p, q])) * Fr(int(dec[5][p].p), int(dec[5][p].q)) * Fr(int(dec[5][q].p), int(dec[5][q].q)) for p in range(8) for q in range(8))) if m > 5 else None)
    # the two fives' own Gram, isometry
    g1 = [[ip(G, E[a], E[b]) for b in range(5)] for a in range(5)]; g2 = [[ip(G, E[a], E[b]) for b in range(5, 10)] for a in range(5, 10)] if m >= 10 else None
    say("  Gram of the five E8 objects == Gram of the first five displaced:", g1 == g2 if g2 else "n/a", "; both delta - 1/%d" % m)
    # A4 of E8 (alpha_5..8) and the displaced A4 (alpha_10..alpha_13)
    if n >= 13:
        a4e = [4, 5, 6, 7]; a4d = [9, 10, 11, 12]
        orth = all(G[i, j] == 0 for i in a4e for j in a4d)
        say("  A4 on alpha_5..8 and A4 on alpha_10..13 mutually orthogonal:", orth, "; alpha_9 joins them (E13's A9 = A4 + node 9 + A4)")
        # saturation of the lattice they span: roots of E13 in their real span
        Bm = sp.Matrix([[1 if i == k else 0 for i in range(n)] for k in a4e + a4d]).T      # 13 x 8
        # primitive closure index via Smith normal form of coordinates
        from sympy.matrices.normalforms import smith_normal_form
        snf = smith_normal_form(Bm, domain=sp.ZZ); inv = [abs(snf[i, i]) for i in range(8)]
        say("  the A4 + A4 (alpha_5..8, alpha_10..13) is a primitive sublattice of the root lattice (Smith invariants all 1):", all(t == 1 for t in inv))
    # H_n and the ten objects
    Hm = wordM(G, hubless(n)); oH = mord(Hm)
    Ev = [sp.Matrix([sp.Rational(x.numerator, x.denominator) for x in e]) for e in E]
    def perm_of(M):
        Ms = sp.Matrix(M.tolist()); out = []
        for a in range(m):
            im = Ms * Ev[a]; idx = [b for b in range(m) if im == Ev[b]]; out.append(idx[0] if idx else None)
        return out
    p1 = perm_of(Hm); say(f"  H_{n} order {oH}; on the {m} objects (index -> index, 0-based): {p1}")
    for k in (2, 3, 5, 6):
        Pk = np.linalg.matrix_power(Hm, k); pk = perm_of(Pk); cyc = sp.combinatorics.Permutation(pk).cyclic_form if None not in pk else None
        say(f"   H^{k}: order {oH // math.gcd(oH, k)}; objects -> {pk}; cycles {cyc}")
    if m == 10:
        shift5 = perm_of(np.linalg.matrix_power(Hm, 5))
        say("  H_13^5 exchanges the two fives (a -> a + 5):", shift5 == [(a + 5) % 10 for a in range(10)], "(so a Weyl element of E13 exchanges the E8 five and the displaced five)")
        sq = perm_of(np.linalg.matrix_power(Hm, 2)); orbs = sp.combinatorics.Permutation(sq).cyclic_form
        say("  H_13^2 orbits:", orbs, "; each orbit mixes the fives:", all(len({o < 5 for o in orb}) == 2 for orb in orbs))
        RES['E13_perm'] = dict(H=p1, H5=shift5, H2_orbits=orbs)
    # action on E8's 240 roots, links
    R8 = np.array(__import__('lib_batch9').ROOTS, dtype=np.int64)
    Rn = np.hstack([R8, np.zeros((240, n - 8), dtype=np.int64)])
    res = {}
    for k in (1, 2, 3, 5, 6, 10, 15):
        Pk = np.linalg.matrix_power(Hm, k); im = (Pk @ Rn.T).T
        stay = (im[:, 8:] == 0).all(1); fixed = (im == Rn).all(1)
        # on the staying roots: cycle structure of the partial map
        res[k] = dict(stay=int(stay.sum()), fixed=int(fixed.sum()))
        say(f"   H_{n}^{k} (order {oH // math.gcd(oH, k)}): E8 roots staying in E8: {int(stay.sum())}; fixed: {int(fixed.sum())}")
    nlv = np.array(nl).T
    for k in (1, 2, 3, 5, 6):
        Pk = np.linalg.matrix_power(Hm, k); imL = Pk @ nlv
        inlinks = [int(any((imL[:, j] == nlv[:, i]).all() for i in range(nlv.shape[1]))) for j in range(nlv.shape[1])]
        spanned = all(((imL[:8, j]) == 0).all() or True for j in range(nlv.shape[1]))
        say(f"   H_{n}^{k} on the {n-8} links n_j: images that are again some n_i: {inlinks}; images orthogonal to E8: {[bool((G[:8] @ imL[:, j] == 0).all()) for j in range(nlv.shape[1])]}")
    RES[f'E{n}_roots'] = res
    # compare with the tick: W, H_8 on E8
    ln9 = __import__('lib_batch9')
    Wm = np.array(ln9.W_MAT, dtype=np.int64); H8 = np.array(ln9.H0_MAT, dtype=np.int64)
    IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R8)}
    def cyc_type(M):
        im = (M @ R8.T).T; p = [IDX[tuple(int(v) for v in r)] for r in im]
        seen = [False] * 240; ct = collections.Counter()
        for i in range(240):
            if not seen[i]:
                L = 0; j = i
                while not seen[j]: seen[j] = True; j = p[j]; L += 1
                ct[L] += 1
        return dict(sorted(ct.items())), p
    say(f"  the tick W (order 30) and the hub-less H_8 (order 30) on the 240 roots: cycle types")
    for k in (3, 6, 15, 10):
        ctW, pW = cyc_type(np.linalg.matrix_power(Wm, k)); ctH, pH = cyc_type(np.linalg.matrix_power(H8, k))
        say(f"   W^{k}: {ctW}   H_8^{k}: {ctH}")
    # H_13^6 versus H_8^6 = Coxeter element of the arm's A4 (nodes 5..8) on the roots that stay
    c6 = np.linalg.matrix_power(Hm, 6); im13 = (c6 @ Rn.T).T; stay13 = (im13[:, 8:] == 0).all(1)
    im8 = (np.linalg.matrix_power(H8, 6) @ R8.T).T
    eq = int(((im13[:, :8] == im8) & stay13[:, None]).all(1).sum())
    say(f"  H_{n}^6 versus H_8^6 (= the arm's A4 Coxeter element): staying roots {int(stay13.sum())}; of them equal under both: {eq}")
    c3 = np.linalg.matrix_power(Hm, 3); im13 = (c3 @ Rn.T).T; stay13 = (im13[:, 8:] == 0).all(1); im8 = (np.linalg.matrix_power(H8, 3) @ R8.T).T
    say(f"  H_{n}^3 versus H_8^3: staying {int(stay13.sum())}; equal {int(((im13[:, :8] == im8) & stay13[:, None]).all(1).sum())}")
    # (d) the arm's five against the tick's turning and still five
    RA = ln9.RA
    def rootset_from_objects(objs):
        s = set()
        for a in range(5):
            for b in range(5):
                if a != b:
                    d = tuple(objs[a][i] - objs[b][i] for i in range(8))
                    if all(x.denominator == 1 for x in d): s.add(tuple(int(x) for x in d))
        return s
    still = rootset_from_objects([tuple(Fr(x) for x in c) for c in RA['c_still']]); turn = rootset_from_objects([tuple(Fr(x) for x in c) for c in RA['c_turn']])
    arm = rootset_from_objects([tuple(E[a][:8]) for a in range(5)]); arm_ok = len(arm)
    comm = {tuple(int(x) for x in r) for r in R8 if all(int(np.array(r) @ np.array(ln9.C8.astype(np.int64))[:, i]) == 0 for i in (4, 5, 6, 7))}
    say(f"  roots from the tick's still five: {len(still)}; turning five: {len(turn)}; the arm's five (eps_1..5 differences = A4 on alpha_5..8): {arm_ok}; commutant of the arm's A4 inside E8: {len(comm)} roots")
    say(f"  literal overlaps (number of common roots): arm & still {len(arm & still)}, arm & turning {len(arm & turn)}, commutant & still {len(comm & still)}, commutant & turning {len(comm & turn)}; arm == commutant? {arm == comm}; still == turning? {still == turn}")
    # g8: the tick W conjugated to the hub-less turn
    g8 = np.array(ln9.RB['g8'], dtype=np.int64)
    say("  g8 W g8^-1 == H0:", bool((g8 @ Wm @ np.round(np.linalg.inv(g8)).astype(np.int64) == H8).all()))
    def img(S):
        return {tuple(int(x) for x in (g8 @ np.array(r))) for r in S}
    say(f"  under g8: image of the tick's turning A4 roots == arm A4: {img(turn) == arm}; == commutant A4: {img(turn) == comm}; image of still == arm: {img(still) == arm}; == commutant: {img(still) == comm}")
    RES['E13_tick'] = dict(overlaps=dict(arm_still=len(arm & still), arm_turn=len(arm & turn), comm_still=len(comm & still), comm_turn=len(comm & turn)),
                           g8_turn_arm=bool(img(turn) == arm), g8_turn_comm=bool(img(turn) == comm), g8_still_arm=bool(img(still) == arm), g8_still_comm=bool(img(still) == comm))

def part_e12_e18():
    say("=" * 70); say("PART 2e. The same, briefly, at E12 (five and four) and E18 (five and ten)")
    for n in (12, 18):
        G = cart(n); E = eps_vectors(n); m = n - 3; B = split_basis(n); Bi = B.inv()
        dec = [Bi * sp.Matrix([sp.Rational(x.numerator, x.denominator) for x in e]) for e in E]
        nl = [link(n, j) for j in range(1, n - 7)]
        ok = all(sp.Matrix([sp.Rational(x.numerator, x.denominator) for x in E[4 + k]]) == sp.Matrix([sp.Rational(x.numerator, x.denominator) for x in E[4]]) - sp.Matrix(THETA + [0] * (n - 8)) - sp.Matrix(nl[k - 1]) for k in range(1, n - 7))
        say(f"E{n}: ring {m} = 5 + {n-8}; eps_(5+k) = (eps_5 - theta) - n_k for k = 1..{n-8}: {ok}; the displaced objects share one E8 part: {len({tuple(dec[a][:8]) for a in range(5, m)}) == 1}; the five share one link part: {len({tuple(dec[a][8:]) for a in range(5)}) == 1}")
        Hm = wordM(G, hubless(n)); oH = mord(Hm)
        Ev = [sp.Matrix([sp.Rational(x.numerator, x.denominator) for x in e]) for e in E]; Ms = sp.Matrix(Hm.tolist())
        p = [[b for b in range(m) if Ms * Ev[a] == Ev[b]][0] for a in range(m)]
        say(f"   H_{n} order {oH}; on the {m} objects: {p} (a single {m}-cycle: {len(sp.combinatorics.Permutation(p).cyclic_form) == 1})")
        # which powers keep the five {0..4} as a set
        keep = []
        for k in range(1, oH + 1):
            Mk = np.linalg.matrix_power(Hm, k); Mks = sp.Matrix(Mk.tolist())
            pk = [[b for b in range(m) if Mks * Ev[a] == Ev[b]][0] for a in range(m)]
            if set(pk[:5]) == set(range(5)): keep.append(k)
            if k >= 40: break
        say(f"   powers k of H_{n} (k <= {min(oH, 40)}) mapping the five E8 objects onto themselves: {keep}")
    say("  E12 and CRY-852: the four displaced eps_(5+k) = (eps_5 - theta) - n_k, k = 1..4, have the form X - n_j of CRY-852's E_(3+j) = tau_4 - n_j with one common X; so the last four of the row are the four displaced objects up to one common shift (algebraic; CRY-852's tau_4 itself was not rebuilt). The arm's ring of nine = five (E8's A4) + four, whereas CRY-852's row of eight orthonormal vectors E_0..E_7 uses nodes 6..12 and breaks at node 5 (CRY-852).")

# ---------------------------------------------------------------- eigenvectors as a ladder
def eig_plus(M):
    """expanding and contracting right eigenvectors of an integer matrix, 50 digits"""
    Mm = mp.matrix(M.tolist()); E, ER = mp.eig(Mm)
    idx = [i for i in range(len(E)) if abs(E[i].imag) < mp.mpf(10)**-30]
    ip_ = max(idx, key=lambda i: E[i].real); im_ = min(idx, key=lambda i: abs(E[i].real - 1 / E[ip_].real))
    vp = ER[:, ip_]; vm = ER[:, im_]
    # real-normalise
    def real(v):
        k = max(range(len(v)), key=lambda i: abs(v[i])); v = v / v[k]; return mp.matrix([t.real for t in v])
    return E[ip_].real, real(vp), E[im_].real, real(vm)

LAD = {}
def part_ladder():
    say("=" * 70); say("PART 3. The stretching turn as a ladder: v_+ (eigenvalue rho_n), v_- (1/rho_n), pairings with the arm's objects")
    ln9 = __import__('lib_batch9'); R8 = np.array(ln9.ROOTS, dtype=np.int64)
    G8 = cart(8)
    for n in (10, 11, 12, 13):
        G = cart(n); Gm = mp.matrix(G.tolist()); E = eps_vectors(n); m = n - 3
        Em = [mp.matrix([mp.mpf(x.numerator) / x.denominator for x in e]) for e in E]
        for order_name, M in (("bipartite G F", bip(n)), ("sequential (4,2,3,5,1,6,..,n)", wordM(G, outward(n)))):
            lam, vp, lm, vm = eig_plus(M)
            say(f"--- E{n}, {order_name}: expanding eigenvalue {mp.nstr(lam, 30)}; product with contracting {mp.nstr(lam * lm, 15)}")
            for nm, v in (("v_+", vp), ("v_-", vm)):
                s = [ (v.T * Gm * Em[a])[0] for a in range(m)]
                # use the first non-zero as the scale
                sc = s[0] if abs(s[0]) > mp.mpf(10)**-20 else s[1]; s = [t / sc for t in s]
                rat = [s[a + 1] / s[a] if abs(s[a]) > mp.mpf(10)**-20 else None for a in range(m - 1)]
                tt = [(s[a + 1] + s[a - 1]) / s[a] if abs(s[a]) > mp.mpf(10)**-20 else None for a in range(1, m - 1)]
                say(f"  {nm}: <{nm}, eps_a>/<{nm}, eps_1> a=1..{m}: {[mp.nstr(t, 12) for t in s]}")
                say(f"      consecutive ratios: {[mp.nstr(t, 12) if t is not None else None for t in rat]}")
                say(f"      (s_(a+1)+s_(a-1))/s_a: {[mp.nstr(t, 18) if t is not None else None for t in tt]}   [sqrt(rho)+1/sqrt(rho) = {mp.nstr(mp.sqrt(lam) + 1 / mp.sqrt(lam), 18)}; rho^(1/2)-ish t for v_-: same]")
                if nm == "v_+" and order_name.startswith("bip"):
                    # fit s_a = A mu^a + B mu^-a with mu + 1/mu = t
                    tconst = tt[0]; spread = max(abs(t - tconst) for t in tt if t is not None)
                    mu = (tconst + mp.sqrt(tconst**2 - 4)) / 2 if tconst**2 > 4 else None
                    say(f"      constant-t test: spread {mp.nstr(spread, 5)}; t = {mp.nstr(tconst, 20)}; mu = {mp.nstr(mu, 20) if mu else None}; mu^2 = {mp.nstr(mu**2, 20) if mu else None}")
                    LAD[(n, 'bip')] = [float(x) for x in s]
                    # sinh test with end boundary x_(n+1) = 0 : s_a ∝ (-1)^a sinh((m + 1 - a) log mu) ? compare ratios of ratios
                    if mu:
                        lm_ = mp.log(abs(mu)); cand = [ (-1)**a * mp.sinh((m + 1 - a) * lm_) for a in range(1, m + 1)]
                        cand = [c / cand[0] for c in cand]
                        say(f"      sinh test: max |s_a - (-1)^a sinh((m+1-a) log mu)/..| = {mp.nstr(max(abs(s[a] - cand[a]) for a in range(m)), 5)} (m = {m})")
            if order_name.startswith("bip"):
                x = [vp[i] for i in range(n)]; y = list(Gm * vp)
                Acl, Bcl = bip_classes(n)
                for nm, q in (("x_k (coordinate on alpha_k)", x), ("y_k = <v_+, alpha_k>", y)):
                    arm = list(range(4, n))      # 0-based indices of alpha_5..alpha_n ; neighbours: hub alpha_4 (index 3) and the next
                    tr_ = [(q[k - 1] + q[k + 1]) / q[k] for k in arm[:-1] if abs(q[k]) > mp.mpf(10)**-20]
                    say(f"  {nm} along the arm alpha_4..alpha_{n}: {[mp.nstr(q[k], 9) for k in range(3, n)]}; (q_(k-1)+q_(k+1))/q_k: {[mp.nstr(t, 12) for t in tr_]}")
                # step-two recurrence of the object pairings: (s_(a+2) + s_(a-2))/s_a
                s = [(vp.T * Gm * Em[a])[0] for a in range(m)]
                t2 = [(s[a + 2] + s[a - 2]) / s[a] for a in range(2, m - 2) if abs(s[a]) > mp.mpf(10)**-20]
                say(f"  step-two test (s_(a+2)+s_(a-2))/s_a, a = 3..{m-2}: {[mp.nstr(t, 14) for t in t2]};  rho + 1/rho = {mp.nstr(lam + 1 / lam, 14)}")
                # even and odd subsequences separately
                for par, nm in ((0, 'odd a'), (1, 'even a')):
                    sub = [s[a] for a in range(par, m, 2)]
                    tt2 = [(sub[i + 1] + sub[i - 1]) / sub[i] for i in range(1, len(sub) - 1) if abs(sub[i]) > mp.mpf(10)**-20]
                    say(f"  {nm}: subsequence recurrence constants {[mp.nstr(t, 14) for t in tt2]}")
            # coordinates along the arms (v_+ in simple-root coordinates, scaled by the hub coordinate)
            hubc = vp[3]
            say(f"  v_+ coordinates (alpha_1..alpha_{n}) / hub: {[mp.nstr(vp[i] / hubc, 10) for i in range(n)]}")
            if order_name.startswith("bip"):
                s2 = [vp[i] / hubc for i in range(n)]
                say(f"  short arms: arm of 2 (alpha_2) = {mp.nstr(s2[1], 12)}; arm of 3 (alpha_3, alpha_1) = {mp.nstr(s2[2], 12)}, {mp.nstr(s2[0], 12)}; ratios along the arm of 3: {mp.nstr(s2[0] / s2[2], 12)}")
                # 240 E8 roots
                Rn = np.hstack([R8, np.zeros((240, n - 8), dtype=np.int64)])
                pv = [(vp.T * Gm * mp.matrix(Rn[i].tolist()))[0] for i in range(240)]
                sc = max(abs(t) for t in pv); pvn = [t / sc for t in pv]
                vals = collections.Counter(mp.nstr(t, 12) for t in pvn)
                say(f"  <v_+, r> for the 240 roots of E8: {len(vals)} distinct values (scale: largest = 1); max {mp.nstr(max(pvn), 8)}, min {mp.nstr(min(pvn), 8)}; sum {mp.nstr(sum(pvn), 5)}; sum of squares {mp.nstr(sum(t * t for t in pvn), 12)}; lead values {[ (k, c) for k, c in vals.most_common(6)]}")
                LAD[(n, 'pv')] = [float(t) for t in pvn]
                # labels, reading A (place) and reading B (copy)
                RA = ln9.RA['labels']; RB = ln9.RB['labels']
                gA = collections.defaultdict(list)
                for i, l in enumerate(RA):
                    tl = l['tl']
                    if l['kind'] in ('Q', 'u^c', 'e^c') and tl is not None: gA[(l['kind'], 'place', tl[1])].append(float(pvn[i]))
                    else: gA[(l['kind'], 'all', 0)].append(float(pvn[i]))
                lines = []
                for k in sorted(gA, key=str):
                    v = gA[k]; lines.append(f"{k[0]}{'@'+str(k[2]) if k[1]=='place' else ''}: n={len(v)} mean {np.mean(v):+.5f} sd {np.std(v):.5f}")
                say("  reading A (tick's frame), mean/sd of <v_+, r> by kind (and place for Q, u^c, e^c):\n    " + "\n    ".join(lines))
                gB = collections.defaultdict(list)
                for i, l in enumerate(RB):
                    if l['name'] is not None: gB[(l['name'], l['copy'])].append(float(pvn[i]))
                    else: gB[(str(l['cls']), None)].append(float(pvn[i]))
                lines = [f"{k[0]}{'@'+str(k[1]) if k[1] is not None else ''}: n={len(v)} mean {np.mean(v):+.5f} sd {np.std(v):.5f}" for k, v in sorted(gB.items(), key=lambda kv: str(kv[0]))]
                say("  reading B (old labels), mean/sd by name and copy:\n    " + "\n    ".join(lines))
                RES[f'pairings_E{n}'] = dict(A={str(k): [float(np.mean(v)), float(np.std(v)), len(v)] for k, v in gA.items()}, B={str(k): [float(np.mean(v)), float(np.std(v)), len(v)] for k, v in gB.items()})
                # projection on E8
                G8m = mp.matrix(G8.tolist())
                for nm, v in (("v_+", vp), ("v_-", vm)):
                    pairs = Gm[:8, :] * v                       # <alpha_i, v>, i <= 8
                    proj = mp.lu_solve(G8m, pairs)             # E8 part in simple-root coordinates
                    nm2 = proj[0]
                    cands = {'b (3,6,8,15,10,6,3,1)': [3, 6, 8, 15, 10, 6, 3, 1], 'omega_4': [10, 15, 20, 30, 24, 18, 12, 6], 'theta': THETA, 'omega_8=theta again no': None}
                    cands.pop('omega_8=theta again no')
                    rhoW = mp.lu_solve(G8m, mp.matrix([1] * 8)); cands['rho_Weyl (sum of fundamental weights)'] = [rhoW[i] for i in range(8)]
                    # PF eigenvector of E8 Cartan matrix (smallest eigenvalue), taken as root coordinates and as coweight coordinates
                    w, V = np.linalg.eigh(G8.astype(float)); pf = np.abs(V[:, 0])
                    cands['PF (as root coordinates)'] = [mp.mpf(float(t)) for t in pf]
                    cands['PF (as pairings, coordinates over fundamental weights)'] = [mp.lu_solve(G8m, mp.matrix([float(t) for t in pf]))[i] for i in range(8)]
                    def nrm(u): return mp.sqrt(sum(u[i] * (G8m * mp.matrix(u))[i] for i in range(8)))
                    pj = [proj[i] for i in range(8)]
                    outs = []
                    for kname, c in cands.items():
                        c = [mp.mpf(t) for t in c]
                        dotp = sum(pj[i] * (G8m * mp.matrix(c))[i] for i in range(8)); cos = dotp / (nrm(pj) * nrm(c))
                        outs.append(f"{kname}: cos {mp.nstr(cos, 8)}")
                    say(f"  E8 part of {nm} (simple-root coordinates, hub-normalised = 1 at alpha_4): {[mp.nstr(proj[i] / proj[3], 10) for i in range(8)]}; squared length/(E8 part's) {mp.nstr(nrm(pj)**2, 10)}")
                    say("     cosines (E8 inner product): " + "; ".join(outs))

def part_poly():
    say("=" * 70); say("PART 4. Polynomials from above: values at small whole numbers, traces of C_n^k")
    marks = [1, 2, 3, 4, 5, 6]; expo = [1, 7, 11, 13, 17, 19, 23, 29]
    allv = {}
    for n in (9, 10, 11, 12, 13):
        P = closed_form(n)
        vals = {x0: int(P.eval(x0)) for x0 in [1, 2, 3, 4, 5, 6, 7, -1, -2]}
        say(f"E{n}: P_n(x) = ({'x^%d(x^3-x-1)+(x^3+x^2-1)' % (n-2)})/(x-1); P_n(1) = {vals[1]}, P_n(-1) = {vals[-1]}, P_n(2) = {vals[2]}, P_n(3) = {vals[3]}, P_n(5) = {vals[5]}, P_n(7) = {vals[7]}; |P_n(1)| = {abs(vals[1])} (the determinant of the Cartan matrix is {int(round(np.linalg.det(cart(n))))}; P_n(1) = det(1 - C) = det Cartan up to sign: {abs(vals[1]) == abs(int(round(np.linalg.det(cart(n)))))})")
        say(f"     factored values: " + "; ".join(f"P({k}) = {sp.factorint(abs(vals[k]))}" for k in (2, 3, 5, 7)))
        allv[n] = vals
        cyc, sal = split_factors(P)
        S = sal[0][0] if sal else None
        say(f"     Salem factor degree {S.degree() if S else 0}; S(1) = {int(S.eval(1)) if S else None}, S(-1) = {int(S.eval(-1)) if S else None}, S(2) = {int(S.eval(2)) if S else None}; cyclotomic part {cyc_str(cyc)}")
        # E8 exponents: values of P_n at exponential points?  roots of unity: P at e^(2 pi i m/30)
        z = [complex(math.cos(2 * math.pi * k / 30), math.sin(2 * math.pi * k / 30)) for k in expo]
        pv = [abs(complex(sp.N(P.as_expr().subs(X, sp.Float(t.real, 30) + sp.I * sp.Float(t.imag, 30)), 12))) for t in z]
        say(f"     |P_n(e^(2 pi i m/30))| for the E8 exponents m = 1,7,11,13,17,19,23,29: {[round(t, 5) for t in pv]}")
    RES['P_values'] = {n: {str(k): v for k, v in vals.items()} for n, vals in allv.items()}
    TR = {}
    for n in (10, 11, 12, 13):
        G = cart(n); C = wordM(G, outward(n)); oH = math.lcm(2, 3, n - 3)
        Co = np.array(C, dtype=object); Pw = Co.copy(); tr = []
        for k in range(1, 61):
            tr.append(int(sum(Pw[i, i] for i in range(n)))); Pw = Pw.dot(Co)
        TR[n] = tr
        P = closed_form(n); co = [int(c) for c in P.all_coeffs()]
        rec_ok = all(sum(co[j] * 0 for j in range(1)) == 0 for _ in [0])
        # Newton: check tr satisfies the recurrence of the characteristic polynomial (monic degree n, factor (x-1) included): use (x-1)P
        full = sp.Poly((X - 1) * P.as_expr(), X).all_coeffs() if False else P.all_coeffs()
        rec = all(sum(int(full[j]) * (tr[k + (n - j)] if True else 0) for j in range(n + 1)) == 0 for k in range(0, 60 - n - 1)) if False else None
        # direct check: s_(k+n) + c_1 s_(k+n-1) + ... + c_n s_k = 0 for the monic char poly of degree n
        cmat = [int(t) for t in sp.Poly(charpoly_int(C), X).all_coeffs()]
        okrec = all(sum(cmat[j] * tr[k + n - j - 1] for j in range(n + 1) if k + n - j - 1 >= 0) == 0 for k in range(1, 60 - n + 1) if k + n - 1 < 60)
        # minimal order: Hankel rank
        H = sp.Matrix(25, 25, lambda i, j: tr[i + j]); rk = H.rank()
        rho = rho_of(split_factors(P)[1][0][0]); dev = max(abs(mp.mpf(tr[k - 1]) - rho**k - rho**(-k)) for k in range(1, 61))
        say(f"E{n}: tr C^k, k = 1..30: {tr[:30]}")
        say(f"     k = 31..60: {tr[30:]}")
        say(f"     recurrence of the characteristic polynomial (order {n}) holds: {okrec}; Hankel rank of the first 25x25 block (minimal recurrence order) {rk}; max |tr C^k - rho^k - rho^-k| over k <= 60: {mp.nstr(dev, 6)}; tr C^30 = {tr[29]}; tr C^ord(H_n) (ord {oH}) = {tr[oH - 1] if oH <= 60 else 'beyond 60'}; tr C^(n-3) = {tr[n - 4]}")
        # periodic part: tr - rho^k - rho^-k - (traces of the other Salem conjugates)  -> fraction: show k mod periods
    RES['traces'] = {str(n): TR[n] for n in TR}

# ---------------------------------------------------------------- candidates (written before any measured number is fetched)
def build_candidates():
    say("=" * 70); say("PART 5a. Candidates, counted BEFORE any measured number is fetched")
    t = RES['table']; cands = []
    def add(cls, label, val):
        v = mp.mpf(val)
        if v == 0: return
        v = abs(v); v = v if v >= 1 else 1 / v
        if v > 1 + 1e-9: cands.append((cls, label, float(mp.log(v))))
    for n in (10, 11, 12, 13):
        oH = math.lcm(2, 3, n - 3); ks = sorted({1, 3, 5, 7, 30, 42, 24, 18, n - 3, oH})
        rho = mp.mpf(t[n]['rho'])
        for k in ks: add('C1', f"rho_{n}^{k}", rho**k)
    for n in (10, 11, 12, 13):
        for key in ('bip',):
            pass
    for (n, nm), s in [((n, 'bip'), LAD[(n, 'bip')]) for n in (10, 11, 12, 13)]:
        for a in range(len(s) - 1):
            if s[a] != 0 and s[a + 1] != 0: add('C2', f"E{n} bip v_+ s_{a+2}/s_{a+1}", s[a + 1] / s[a])
    for (n, nm), s in LAD.items():
        pass
    for n in (10, 11, 12, 13):
        tr = RES['traces'][str(n)]; oH = math.lcm(2, 3, n - 3); ks = sorted({1, 3, 5, 7, 30, 42, 24, 18, n - 3, oH})
        ks = [k for k in ks if k <= 60]
        for k1, k2 in itertools.combinations(ks, 2):
            a, b = tr[k2 - 1], tr[k1 - 1]
            if a != 0 and b != 0: add('C3', f"E{n} tr C^{k2}/tr C^{k1}", mp.mpf(a) / b)
    r = {n: mp.mpf(t[n]['rho']) for n in (10, 11, 12)}
    lr = {n: mp.log(r[n]) for n in r}
    for a, b, c in itertools.product(range(13), repeat=3):
        if (a, b, c) != (0, 0, 0): cands.append(('C4', f"rho10^{a} rho11^{b} rho12^{c}", float(a * lr[10] + b * lr[11] + c * lr[12])))
    cnt = collections.Counter(c[0] for c in cands)
    say("candidate counts by class (C2 uses only the bipartite order's v_+ ratios in this build; the sequential order and v_- ratios are listed in part 3 but not counted):", dict(cnt), "; total", len(cands))
    say("targets: 6 ratios (m_mu/m_e, m_tau/m_mu, m_c/m_u, m_t/m_c, m_s/m_d, m_b/m_s) -> look-elsewhere count = candidates x targets =", len(cands) * 6)
    RES['candidates'] = [dict(cls=c[0], label=c[1], logv=c[2]) for c in cands]
    RES['n_candidates'] = len(cands)

def run_compute():
    part_table(); part_e13(13); part_e12_e18(); part_ladder(); part_poly(); build_candidates()
    json.dump(RES, open(D / 'results.json', 'w'), indent=1, default=str)
    open(D / 'out.txt', 'w').write("\n".join(OUT) + "\n")

# ---------------------------------------------------------------- stage fetch: measured numbers (guide only) and the null
def pdg(node):
    r = subprocess.run(['curl', '-s', '-A', 'generic-client', f'https://pdgapi.lbl.gov/summaries/{node}'], capture_output=True, text=True, timeout=60)
    return r.stdout
CACHE1876 = Path('/private/tmp/the assistant-501/<local-path>')
def load_masses():
    raw = json.load(open(D / 'pdg_raw.json')); m = {}
    for node, nm in (('S003M', 'e'), ('S004M', 'mu'), ('S035M', 'tau'), ('Q002M', 'u'), ('Q001M', 'd'), ('Q003M', 's'), ('Q004M', 'c'), ('Q005M', 'b'), ('Q007TP', 't')):
        pv = json.loads(raw[node])['pdg_values'][0]; unit = pv['unit']; f = {'MeV': 1.0, 'GeV': 1000.0}[unit]
        err = max(pv['error_positive'], pv['error_negative'])
        m[nm] = (pv['value'] * f, err * f)
    return m
MEM_MZ = {   # FROM MEMORY (values at the Z mass, running masses; Xing-Zhang-Zhou type tables); relative errors from memory too.  Guide only.
    'e': (0.486570, 1e-5), 'mu': (102.7181, 1e-5), 'tau': (1746.17, 1e-4), 'u': (1.27, 0.36), 'd': (2.90, 0.42), 's': (55.0, 0.28),
    'c': (619.0, 0.136), 'b': (2890.0, 0.031), 't': (171700.0, 0.0175)}
FAM = {'lepton': ('e', 'mu', 'tau'), 'up': ('u', 'c', 't'), 'down': ('d', 's', 'b')}
def ln_ratios(mass, rel, floor=0.0, quarks=True):
    """mass: name -> (value, abs err) or (value, rel err) given by flag rel.  returns per family ([D1, D2], [s1, s2], and the full-correlation matrix is ignored: neighbouring ratios share a mass; carried as diagonal, said so)"""
    out = {}
    for fam, (a, b, c) in FAM.items():
        v = {k: mass[k][0] for k in (a, b, c)}
        sg = {k: (mass[k][1] if rel else mass[k][1] / mass[k][0]) for k in (a, b, c)}
        if fam != 'lepton': sg = {k: max(sg[k], floor) for k in sg}
        D1 = math.log(v[b] / v[a]); D2 = math.log(v[c] / v[b])
        out[fam] = ([D1, D2], [math.hypot(sg[a], sg[b]), math.hypot(sg[b], sg[c])], sg)
    return out

def chi2sf(chi, dof):
    if dof <= 0: return None
    return float(mp.gammainc(mp.mpf(dof) / 2, mp.mpf(chi) / 2, mp.inf, regularized=True))

def data_side(mass, label, rel=False):
    say(f"-- data side, {label}")
    out = {}
    L = ln_ratios(mass, rel)
    for fam, (D, S, sg) in L.items():
        R = D[1] / D[0]; eR = abs(R) * math.hypot(S[0] / D[0], S[1] / D[1])
        say(f"   {fam}: ln(m2/m1) = {D[0]:.6f} +- {S[0]:.6f}; ln(m3/m2) = {D[1]:.6f} +- {S[1]:.6f}; ratio of the two logs = {R:.5f} +- {eR:.5f} (errors independent: neighbouring ratios share a mass, correlation ignored)")
        out[fam] = dict(D=D, S=S, R=R, eR=eR)
    for g, (a, b, c) in enumerate(zip(FAM['lepton'], FAM['up'], FAM['down'])):
        pass
    for g, nm in enumerate(('1st', '2nd', '3rd')):
        l, u, d = FAM['lepton'][g], FAM['up'][g], FAM['down'][g]
        say(f"   generation {nm}: ln(m_{u}/m_{d}) = {math.log(mass[u][0]/mass[d][0]):.4f}; ln(m_{l}/m_{d}) = {math.log(mass[l][0]/mass[d][0]):.4f}; ln(m_{u}/m_{l}) = {math.log(mass[u][0]/mass[l][0]):.4f}")
    rng = np.random.default_rng(1877)
    for fam, (a, b, c) in FAM.items():
        smp = []
        for k in (a, b, c):
            rel_e = mass[k][1] if rel else mass[k][1] / mass[k][0]
            smp.append(mass[k][0] * (1 + rel_e * rng.standard_normal(20000)))
        smp = [np.clip(x, 1e-12, None) for x in smp]
        res = {}
        for pat, sg_ in (('+++', (1, 1, 1)), ('-++', (-1, 1, 1)), ('+-+', (1, -1, 1)), ('++-', (1, 1, -1))):
            q = (smp[0] + smp[1] + smp[2]) / (sg_[0] * np.sqrt(smp[0]) + sg_[1] * np.sqrt(smp[1]) + sg_[2] * np.sqrt(smp[2]))**2
            res[pat] = (float(np.mean(q)), float(np.std(q)))
        say(f"   Koide Q = (sum m)/(sum s_i sqrt m_i)^2, signed roots {fam}: " + "; ".join(f"{p}: {v[0]:.5f} +- {v[1]:.5f}" for p, v in res.items()) + "  (2/3 = 0.66667)")
        out[fam]['koide'] = res
    return out

def tables_M1():
    shapes = {'(0,1,2) place index; rungs 1,3,5 / 3,5,7; ring sizes 5,6,7': (0, 1, 2), '(0,1,3) triangular; clocks 2,3,5; Coxeter numbers 12,18,30; rungs 1,3,7': (0, 1, 3),
              '(0,2,3) rungs 1,5,7': (0, 2, 3), '(0,1,4) squares': (0, 1, 4)}
    T = []
    for nm, sh in shapes.items():
        for pm in itertools.permutations(range(3)):
            T.append((f"{nm} -> (e,mu,tau)={tuple(sh[p] for p in pm)}", tuple(sh[p] for p in pm)))
    return T
def tables_M2():
    z = np.load(CACHE1876); UP, DN = z['up'], z['down']
    PAIRS = list(itertools.combinations(range(5), 2)); TRc = [PAIRS.index(tuple(x for x in (0, 1, 2) if x != g)) for g in (0, 1, 2)]
    seen = {}
    for m in range(1023):
        d3 = DN[m][np.ix_([0, 1, 2], TRc)]; u3 = UP[m][np.ix_([0, 1, 2], [0, 1, 2])]
        var = {'min+diag': (tuple(int(UP[m, p, p]) for p in range(3)), tuple(int(DN[m, p].min()) for p in range(3))),
               'd3diag+diag': (tuple(int(u3[p, p]) for p in range(3)), tuple(int(d3[p, p]) for p in range(3))),
               'rowsum+rowsum': (tuple(int(u3[p].sum()) for p in range(3)), tuple(int(d3[p].sum()) for p in range(3)))}
        for vn, (up, dn) in var.items():
            if max(up) >= 99 or max(dn) >= 99: continue
            if len(set(dn)) == 1: continue
            seen.setdefault((vn, up, dn), m)
    T = []
    for (vn, up, dn), m in sorted(seen.items()):
        for pm in itertools.permutations(range(3)):
            T.append((f"{vn} set#{m} up{tuple(up[p] for p in pm)} dn{tuple(dn[p] for p in pm)}", tuple(up[p] for p in pm), tuple(dn[p] for p in pm)))
    return T, len(seen)
def diffs(t): return (t[1] - t[0], t[2] - t[1])

def wls(A, y, sig):
    A = np.array(A, float); y = np.array(y, float); w = 1 / np.array(sig, float)**2
    AtWA = A.T @ (A * w[:, None]); cov = np.linalg.inv(AtWA); x = cov @ (A.T @ (w * y)); r = y - A @ x
    chi = float((w * r * r).sum()); return x, np.sqrt(np.diag(cov)), chi

def tower_list():
    t = {n: mp.mpf(RES_T[n]['rho']) for n in range(10, 25)}
    L = {}
    for n in range(10, 25):
        oH = math.lcm(2, 3, n - 3)
        for k in sorted({1, n - 3, oH, 30, 42, 24, 18}):
            L[f"{k} ln rho_{n}"] = float(k * mp.log(t[n]))
    for k in sorted({1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 15, 18, 24, 30, 42}):
        L[f"{k} ln plastic"] = float(k * mp.log(PLASTIC))
    L['ln 2'] = math.log(2); L['ln golden'] = math.log((1 + 5**0.5) / 2); L['pi/30'] = math.pi / 30
    return L

def fitset(dataset, floor, quark_rel, label):
    """returns summary for M1, M2, M3 on the three data subsets"""
    LR = ln_ratios(dataset, quark_rel, floor)
    return LR

def run_analysis():
    global RES_T
    R = json.load(open(D / 'results.json')); RES_T = {int(k): v for k, v in R['table'].items()}
    for k in list(R.keys()): RES[k] = R[k]
    say("=" * 70); say("PART 5b. Measured values (PDG service; guide only) and the six target ratios")
    mass = load_masses()
    say("PDG masses in MeV (value, error):", {k: (round(v[0], 5), v[1]) for k, v in mass.items()})
    RES['mass_pdg'] = mass
    rel_ln = {}
    D_pdg = data_side(mass, "PDG, as given (u, d, s at 2 GeV; c, b at their own mass; t direct)")
    D_mem = data_side(MEM_MZ, "FROM MEMORY, common scale M_Z (marked: guide only)", rel=True)
    RES['data_side'] = dict(pdg=D_pdg, memory_mz=D_mem)
    # ---- candidates against the targets, null
    cands = RES['candidates']; allv = np.sort(np.array([c['logv'] for c in cands]))
    c1 = np.sort(np.array([c['logv'] for c in cands if c['cls'] == 'C1']))
    nlist = {n: np.sort(np.array([math.log(float(mp.mpf(RES_T[n]['rho'])**k)) for k in {1, 3, 5, 7, 30, 42, 24, 18, n - 3, math.lcm(2, 3, n - 3)}])) for n in (10, 11, 12, 13)}
    def mind(arr, x):
        i = np.searchsorted(arr, x); lo = arr[np.clip(i - 1, 0, len(arr) - 1)]; hi = arr[np.clip(i, 0, len(arr) - 1)]
        return np.minimum(np.abs(x - lo), np.abs(x - hi))
    def stat_all(r1, r2): return np.maximum(mind(allv, r1), mind(allv, r2))
    def stat_c1(r1, r2): return np.maximum(mind(c1, r1), mind(c1, r2))
    def stat_samen(r1, r2): return np.min([np.maximum(mind(a, r1), mind(a, r2)) for a in nlist.values()], axis=0)
    rng = np.random.default_rng(18770)
    say("Per family: the real statistic S (the larger log-distance of the two ratios to their nearest candidate; relative error = exp(S) - 1) and the share of 10,000 random triples (same spread m3/m1, middle mass log-uniform) with S at most as large; three candidate pools: all %d, C1 only (%d), C1 with the same n for both ratios" % (len(allv), len(c1)))
    out5 = {}
    for fam in ('lepton', 'up', 'down'):
        Dv = D_pdg[fam]['D']; r1, r2 = Dv[0], Dv[1]; tot = r1 + r2
        u = rng.uniform(0, tot, 10000)
        row = {}
        for nm, f in (('all', stat_all), ('C1', stat_c1), ('C1 same n', stat_samen)):
            s_real = float(f(np.array([r1]), np.array([r2]))[0]); s_null = f(u, tot - u)
            row[nm] = dict(S=s_real, rel_err_pct=100 * (math.exp(s_real) - 1), p=float((s_null <= s_real).mean()))
        out5[fam] = row
        say(f"   {fam}: ratios {math.exp(r1):.4f}, {math.exp(r2):.4f}; " + "; ".join(f"{k}: S = {v['S']:.4f} (about {v['rel_err_pct']:.2f}% off), null chance {v['p']:.3f}" for k, v in row.items()))
    # best individual candidate per target
    for fam, (a, b, c) in FAM.items():
        for j in (0, 1):
            x = D_pdg[fam]['D'][j]; best = sorted(cands, key=lambda c_: abs(c_['logv'] - x))[:2]
            say(f"   target ln ratio {fam} #{j+1} = {x:.4f} (ratio {math.exp(x):.3f}): nearest candidates " + "; ".join(f"{b_['label']} (= {math.exp(b_['logv']):.3f}, off by {100*(math.exp(abs(b_['logv']-x))-1):.2f}%)" for b_ in best))
    say("Look-elsewhere: %d candidates x 6 targets = %d comparisons; with candidates spread over a log-range of about %.1f and 6 targets, the expected nearest-neighbour miss for random targets is the null above; a hit is a lead only." % (len(allv), len(allv) * 6, allv.max() - allv.min()))
    RES['part5'] = out5

    # ---------------------------------------------------------------- step 6
    say("=" * 70); say("STEP 6. Solving backwards: ln m(kind, g) = a_kind + sum_i x_i N_i(kind, g), tables N from the structure")
    M1 = tables_M1(); M2, nM2 = tables_M2()
    say(f"counts: M1 {len(M1)} tables (4 shapes x 6 orders); M2 {nM2} distinct non-flat (up, down) rung pairs from 1023 link sets x 6 orders = {len(M2)} tables; M3 pairs of M1 tables: {len(list(itertools.combinations(range(len(M1)), 2)))}")
    ex = [t for t in M2][:3]
    L = tower_list(); say(f"tower list for the solved sizes: {len(L)} numbers (k ln rho_n for n = 10..24 and k in {{1, n-3, ord H_n, 30, 42, 24, 18}}, k ln plastic for 15 k, ln 2, ln golden, pi/30); match = |x| within max(2 sigma_x, 1%) of an entry")
    Lvals = np.array(sorted(L.values())); Lnames = sorted(L, key=L.get)
    def listmatch(x, sx):
        tol = max(2 * sx, 0.01 * abs(x)); idx = [i for i, v in enumerate(Lvals) if abs(abs(x) - v) <= tol]
        return [Lnames[i] for i in idx]
    summaries = {}
    for dsname, dataset, rel, floor in (("PDG errors", mass, False, 0.0), ("PDG, quark mass floor 0.15 (my choice)", mass, False, 0.15), ("memory M_Z (marked)", MEM_MZ, True, 0.0)):
        LR = ln_ratios(dataset, rel, floor)
        say(f"--- data set: {dsname}")
        def eqs(kinds, tabs_for_kind):
            A = []; y = []; sg = []
            for kd in kinds:
                n1, n2 = diffs(tabs_for_kind[kd]); A += [[n1], [n2]]; y += LR[kd][0]; sg += LR[kd][1]
            return A, y, sg
        for sub, kinds in (('L', ['lepton']), ('LD', ['lepton', 'down']), ('LDU', ['lepton', 'down', 'up'])):
            res1 = []
            for nm, t in M1:
                A, y, sg = eqs(kinds, {k: t for k in kinds})
                if all(abs(a[0]) == 0 for a in A): continue
                x, sx, chi = wls(A, y, sg); dof = len(y) - 1; res1.append((chi / dof, chi, dof, float(x[0]), float(sx[0]), nm))
            res2 = []
            for nm, up, dn in M2:
                A, y, sg = eqs(kinds, {'lepton': dn, 'down': dn, 'up': up})
                if all(abs(a[0]) == 0 for a in A): continue
                x, sx, chi = wls(A, y, sg); dof = len(y) - 1; res2.append((chi / dof, chi, dof, float(x[0]), float(sx[0]), nm))
            for nmm, res in (('M1', res1), ('M2', res2)):
                res.sort(); good = [r for r in res if chi2sf(r[1], r[2]) > 0.05]
                say(f"  {sub} (eq {2*len(kinds)}, unknowns 1, dof {2*len(kinds)-1}), {nmm}: {len(res)} tables; chi2/dof of the best three: " + "; ".join(f"{r[0]:.3g} [{r[5]}, x = {r[3]:.5f} +- {r[4]:.5f}]" for r in res[:3]) + f"; tables with p > 0.05: {len(good)}")
                summaries[(dsname, sub, nmm)] = dict(n=len(res), best=[r[:5] + (r[5],) for r in res[:5]], n_good=len(good))
            # M3
            if sub == 'L':
                say("  L with two unknowns: 2 equations, 2 unknowns: exact for any pair of tables with independent difference vectors (a definition, no test).")
            else:
                res3 = []
                for i, j in itertools.combinations(range(len(M1)), 2):
                    A, y, sg = [], [], []
                    for kd in kinds:
                        for g in (0, 1):
                            A.append([M1[i][1][g + 1] - M1[i][1][g], M1[j][1][g + 1] - M1[j][1][g]]); y.append(LR[kd][0][g]); sg.append(LR[kd][1][g])
                    if abs(np.linalg.det(np.array(A[:2], float))) < 1e-9: continue
                    x, sx, chi = wls(A, y, sg); dof = len(y) - 2; res3.append((chi / dof, chi, dof, [float(t) for t in x], [float(t) for t in sx], f"{M1[i][0][:12]}|{M1[j][0][:12]}"))
                res3.sort(key=lambda r: r[0]); good = [r for r in res3 if chi2sf(r[1], r[2]) > 0.05]
                say(f"  {sub}, M3 two unknowns (dof {len(y)-2}): {len(res3)} pairs; best chi2/dof {res3[0][0]:.3g}; pairs with p > 0.05: {len(good)}")
                summaries[(dsname, sub, 'M3')] = dict(n=len(res3), best=res3[:3], n_good=len(good))
    RES['step6'] = {f"{k[0]} | {k[1]} | {k[2]}": v for k, v in summaries.items()}
    # ---- leptons alone with the list, and the null
    say("-- leptons alone (the only precise numbers): misfit of the log-ratio Delta_2/Delta_1 and match of x to the tower list; null of 10,000 random triples with the same spread m_tau/m_e")
    Dl = D_pdg['lepton']['D']; tot = Dl[0] + Dl[1]
    allT = [("M1 " + nm, t) for nm, t in M1] + [("M2 " + nm, dn) for nm, up, dn in M2]
    def lep_pass(r1, r2, tol=0.01):
        hits = []; matches = []
        for nm, t in allT:
            n1, n2 = diffs(t)
            if n1 == 0 or n2 == 0 or n1 * n2 < 0: continue
            Rp = n2 / n1; Rd = r2 / r1
            if abs(Rp / Rd - 1) <= tol:
                x = (r1 + r2) / (n1 + n2); hits.append((nm, Rp, x)); ml = listmatch(x, 0.0)
                if ml: matches.append((nm, x, ml))
        return hits, matches
    hits, matches = lep_pass(Dl[0], Dl[1])
    say(f"   real data: R = ln(m_tau/m_mu)/ln(m_mu/m_e) = {Dl[1]/Dl[0]:.5f}; tables with a predicted n2/n1 within 1% of R: {len(hits)} ({sorted({(round(h[1],4)) for h in hits})}); of those with x matching a tower-list entry within 1%: {len(matches)}")
    for nm, x, ml in matches[:6]: say(f"      {nm}: x = {x:.5f} matches {ml[:3]}")
    # best misfit overall
    def best_misfit(r1, r2):
        b = 9.0
        for nm, t in allT:
            n1, n2 = diffs(t)
            if n1 == 0 or n2 == 0 or n1 * n2 < 0: continue
            b = min(b, abs((n2 / n1) / (r2 / r1) - 1))
        return b
    bm = best_misfit(Dl[0], Dl[1]); say(f"   best relative misfit of R over all {len(allT)} tables: {100*bm:.2f}%")
    rng = np.random.default_rng(187701); nh = []; nm_ = []; bmn = []
    for _ in range(10000):
        u = rng.uniform(0, tot); h, m_ = lep_pass(u, tot - u); nh.append(len(h)); nm_.append(len(m_)); bmn.append(best_misfit(u, tot - u))
    nh = np.array(nh); nm_ = np.array(nm_); bmn = np.array(bmn)
    say(f"   null (10,000): share with at least as many 1%-fitting tables as the real data ({len(hits)}): {float((nh >= len(hits)).mean()):.3f}; with at least as many list matches ({len(matches)}): {float((nm_ >= len(matches)).mean()):.3f}; with best misfit at most the real {100*bm:.2f}%: {float((bmn <= bm).mean()):.3f}; mean number of 1%-fitting tables {nh.mean():.2f}")
    RES['lepton_null'] = dict(hits=len(hits), matches=len(matches), best_misfit_pct=100 * bm, p_hits=float((nh >= len(hits)).mean()), p_matches=float((nm_ >= len(matches)).mean()), p_best=float((bmn <= bm).mean()))
    # precise-number count
    say("-- count: precise independent numbers the data supply: 2 (ln m_mu/m_e to %.0e, ln m_tau/m_mu to %.0e); the quark ratios carry 1 to 40%% errors and scheme dependence (u, d, s at 2 GeV vs c, b, t at their own scales) so they constrain at most to the factor of two; unknowns per model: M1/M2 one x (plus three offsets a_kind absorbed by taking ratios); M3 two. So with leptons alone a one-unknown model is testable once (1 dof); a two-unknown model on leptons is a definition; a model is testable beyond leptons only to the quark precision." % (D_pdg['lepton']['S'][0], D_pdg['lepton']['S'][1]))
    json.dump(RES, open(D / 'results.json', 'w'), indent=1, default=str)
    open(D / 'out.txt', 'a').write("\n".join(OUT) + "\n")

def run_fetch():
    R = json.load(open(D / 'results.json'))
    say("=" * 70); say("PART 5b. Measured ratios (PDG, guide only) against the counted candidates; null of 10,000 random triples")
    raw = {}
    for node in ('S003M', 'S004M', 'S035M', 'Q001M', 'Q002M', 'Q003M', 'Q004M', 'Q005M', 'Q007TP'):
        raw[node] = pdg(node)
    (D / 'pdg_raw.json').write_text(json.dumps(raw))
    say("raw responses saved in pdg_raw.json; lengths", {k: len(v) for k, v in raw.items()})
    return raw

if __name__ == '__main__':
    if STAGE == 'compute': run_compute()
    elif STAGE == 'fetch': run_fetch()
    elif STAGE == 'analysis': run_analysis()
