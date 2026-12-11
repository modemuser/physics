#!/usr/bin/env python3
"""Run 1876: is there a ring of seven?  E10's arm, order-7 elements of W(E8), W(E7), braiding, three-five-seven, rungs.
Exact integers / Fractions / permutations.  Writes only inside sims/run1876.  No Lean.
Imports (read-only) sims/batch9/lib_batch9.py; the rung machinery of run 1875 (shape.py) is copied in the section 'rungs'.
usage: run.py [part ...]   parts: e10 seven braid triple rungs  (default: all)"""
import sys, json, itertools, collections, random, time, signal
sys.dont_write_bytecode = True
sys.path.insert(0, '<local-path>'); sys.path.insert(0, '<local-path>')
import numpy as np, sympy as sp
from fractions import Fraction as Fr
from pathlib import Path
from sympy.combinatorics import Permutation, PermutationGroup
import lib_batch9 as ln9
D = Path(__file__).resolve().parent
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
random.seed(1876); np.random.seed(1876)
PARTS = sys.argv[1:] or ['e10', 'seven', 'braid', 'triple', 'rungs']

# ------------------------------------------------------------------ E_n from the diagram (Bourbaki), simple-root coordinates
def cart(n):
    G = 2 * np.eye(n, dtype=np.int64)
    for a, b in [(1, 3), (3, 4), (2, 4)] + [(k, k + 1) for k in range(4, n)]: G[a - 1, b - 1] = G[b - 1, a - 1] = -1
    return G
def Sm(G, i):
    M = np.eye(len(G), dtype=np.int64); M[i - 1, :] -= G[i - 1]; return M
def wordM(G, ws):
    M = np.eye(len(G), dtype=np.int64)
    for k in ws: M = Sm(G, k) @ M
    return M
def mord(M, cap=5000):
    P = M.copy(); k = 1; I = np.eye(len(M), dtype=np.int64)
    while not (P == I).all():
        P = P @ M; k += 1
        if k > cap: return None
    return k
def hubless(n): return [2, 3, 5, 1] + list(range(6, n + 1))
def outward(n): return [4, 2, 3, 5, 1] + list(range(6, n + 1))
R8 = np.array(ln9.ROOTS, dtype=np.int64); C8 = ln9.C8.astype(np.int64)

def part_e10():
    say("=" * 70); say("PART 1. Where seven lives: E_n for n = 8..12 from the Cartan matrix of the diagram (arms 2, 3, n-3 at the hub, node 4)")
    tab = {}
    for n in range(8, 13):
        G = cart(n); H = hubless(n); Hm = wordM(G, H); o = mord(Hm)
        cp = sp.Matrix(Hm.tolist()).charpoly().as_expr(); x = sp.Symbol('lambda')
        cp = sp.Poly(cp, sp.Symbol('lambda')) if False else sp.Matrix(Hm.tolist()).charpoly(x).as_expr()
        fac = sp.factor_list(cp)[1]
        nul = sp.Matrix((Hm - np.eye(n, dtype=np.int64)).tolist()).nullspace()
        fixed = []
        for v in nul:
            den = sp.ilcm(*[sp.Rational(t).q for t in v]); w = [int(t * den) for t in v]
            g = int(np.gcd.reduce(w)); w = [t // g for t in w]
            nrm = int(np.array(w) @ G @ np.array(w)); fixed.append((w, nrm))
        gram_det = int(round(np.linalg.det(G)))
        say(f"E{n}: det Gram {gram_det}; hub-less turn H_{n} (reflections {H}): order {o}; charpoly factors {[(str(f), m) for f, m in fac]}; fixed vectors (coords, norm): {fixed}")
        # clocks: orders of the commuting Coxeter elements: A1 -> 2, A2 -> 3, A_{n-4} -> n-3
        tab[n] = dict(order=o, fixed=fixed, clocks=[2, 3, n - 3], det=gram_det)
        # the long arm's objects: A_{n-4} (nodes 5..n) permutes n-3 vectors: five in E8 (nodes 5..8), n-8 displaced
        say(f"   long arm: A_{n-4} on nodes 5..{n} permutes {n-3} vectors = 5 (E8's A4, nodes 5..8) + {max(n-8,0)} displaced (nodes 9..{n}); clock of {n-3}")
    RES['table'] = tab
    G = cart(10); H10 = wordM(G, hubless(10)); say("\nE10 in detail: H_10 =", hubless(10))
    # (a) action on the 240 roots of E8
    Rn = np.hstack([R8, np.zeros((240, 2), dtype=np.int64)])
    img = (H10 @ Rn.T).T
    norms = np.einsum('ij,jk,ik->i', img, G, img); assert (norms == 2).all()
    inE8 = (img[:, 8:] == 0).all(1)
    say(f"H_10 on the 240 roots of E8: images all norm 2 (real roots of E10); images still in E8: {int(inE8.sum())}; outside: {int((~inE8).sum())}")
    pat = collections.Counter(tuple(int(t) for t in r[8:]) for r in img[~inE8]); say("   (coord 9, coord 10) of the images outside E8:", dict(sorted(pat.items(), key=lambda kv: -kv[1])[:12]), "... distinct", len(pat))
    fixr = int((img == Rn).all(1).sum()); say("   roots of E8 fixed by H_10:", fixr)
    # which roots stay: orthogonal to what?
    stay = [tuple(int(t) for t in Rn[i][:8]) for i in range(240) if inE8[i]]
    say("   the staying roots span rank", np.linalg.matrix_rank(np.array(stay)) if stay else 0, "; example", stay[:4])
    RES['H10_E8'] = dict(inE8=int(inE8.sum()), outside=int((~inE8).sum()), fixed=fixr)
    # powers
    for k in (2, 3, 6, 7, 14, 21):
        Pk = np.linalg.matrix_power(H10, k); im = (Pk @ Rn.T).T; st = int((im[:, 8:] == 0).all(1).sum())
        say(f"   H_10^{k} (order {42 // np.gcd(42, k)}): roots of E8 kept in E8: {st}")
    # (a) seven objects
    A6 = sp.Matrix(G[4:10, 4:10].tolist()); inv = A6.inv()
    w1 = [inv[0, j] for j in range(6)]            # fundamental weight of node 5: sum w1_j beta_j
    E = [None] * 7
    E[0] = sp.Matrix([0, 0, 0, 0] + [-t for t in w1])
    for a in range(1, 7): E[a] = E[a - 1] + sp.Matrix([0] * (3 + a) + [1] + [0] * (10 - 4 - a))   # + beta_a (node 4+a)
    Gs = sp.Matrix(G.tolist())
    gram = sp.Matrix(7, 7, lambda i, j: (E[i].T * Gs * E[j])[0, 0])
    say("seven objects eps_a (A6 weights, the orbit of -w1): Gram = delta_ab - 1/7:", gram == sp.eye(7) - sp.ones(7, 7) / 7)
    Hs = sp.Matrix(H10.tolist()); perm_H = []
    for a in range(7):
        im = Hs * E[a]; idx = [b for b in range(7) if im == E[b]]; perm_H.append(idx[0] if idx else None)
    say("H_10 on the seven objects (index -> index):", perm_H, "(None = not an object: A1 and A2 factors act on them too)")
    Ca = sp.Matrix(wordM(G, [5, 6, 7, 8, 9, 10]).tolist()); pc = [[b for b in range(7) if Ca * E[a] == E[b]][0] for a in range(7)]
    say("Coxeter element of A6 (nodes 5..10, the part of H_10 that cycles): ", pc, "= a 7-cycle:", len(set(pc)) == 7 and sorted(collections.Counter(Permutation(pc).cycle_structure.items()).items()))
    # basis E8, delta, delta'
    delta = [2, 3, 4, 6, 5, 4, 3, 2, 1, 0]; assert (G @ np.array(delta))[:9].tolist() == [0] * 9
    dp = delta[:]; dp[9] = 1
    say("delta = (2,3,4,6,5,4,3,2,1,0) = theta + alpha_9 (null, <delta,alpha_i> = 0 for i <= 9); delta' = delta + alpha_10: norm", int(np.array(dp) @ G @ np.array(dp)), "; <delta,delta'> =", int(np.array(delta) @ G @ np.array(dp)), "(E10 = E8 + U, U the null pair)")
    B = sp.Matrix([[1 if i == j else 0 for j in range(8)] + [delta[i], dp[i]] for i in range(10)])
    out7 = []
    for a in range(7):
        c = B.inv() * E[a]; out7.append([str(t) for t in c])
        say(f"   eps_{a+1} = sum c_i alpha_i (i<=8) + c_d delta + c_d' delta':  7 c = {[int(7*t) for t in c]}")
    say("   differences: eps_{a+1} - eps_a = alpha_{4+a}: a = 1..4 are simple roots of E8; a = 5: alpha_9 = delta - theta; a = 6: alpha_10 = delta' - delta.  So eps_6 = eps_5 + delta - theta, eps_7 = eps_5 - theta + delta'.")
    RES['seven_objects_E10'] = out7
    inE8pairs = sum(1 for a in range(7) for b in range(a + 1, 7) if all((E[a] - E[b])[i] == 0 for i in (8, 9)))
    say("pairs (a<b) with eps_a - eps_b inside E8:", inE8pairs, "of 21 (= C(5,2) = 10 expected: the five of E8's A4 are mutually E8; the other two are displaced)")
    # (c) full turn
    W10 = wordM(G, outward(10)); x = sp.Symbol('x'); cpw = sp.Matrix(W10.tolist()).charpoly(x).as_expr()
    lehmer = x**10 + x**9 - x**7 - x**6 - x**5 - x**4 - x**3 + x + 1
    ev = np.linalg.eigvals(W10.astype(float)); lam = max(abs(ev))
    say(f"\nfull turn W_10 (all ten reflections, outward order): charpoly {sp.factor(cpw)}; equals Lehmer's polynomial (from memory) x^10+x^9-x^7-x^6-x^5-x^4-x^3+x+1: {sp.expand(cpw - lehmer) == 0}; largest |eigenvalue| {lam:.6f}")
    for n in (9, 11, 12):
        Gn = cart(n); Wn = wordM(Gn, outward(n)); cpn = sp.Matrix(Wn.tolist()).charpoly(x).as_expr(); evn = np.linalg.eigvals(Wn.astype(float))
        say(f"   full turn at E{n}: charpoly {sp.factor(cpn)}; largest |eigenvalue| {max(abs(evn)):.6f}")
    RES['full_turn_E10'] = dict(charpoly=str(sp.factor(cpw)), lehmer=bool(sp.expand(cpw - lehmer) == 0), lam=float(lam))

# ------------------------------------------------------------------ E8 as permutations of the 240 roots
R = R8; N = 240; C = C8; I8 = np.eye(8, dtype=np.int64)
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R)}
def refl(r): r = np.asarray(r, dtype=np.int64); return I8 - np.outer(r, C @ r)
S = {k: refl(I8[k - 1]) for k in range(1, 9)}
def word(ws, sth=None):
    M = I8.copy()
    for k in ws: M = (sth if k == 0 else S[k]) @ M
    return M
def perm(M):
    im = (M @ R.T).T
    return np.array([IDX[tuple(int(v) for v in r)] for r in im], dtype=np.int64)
SP = {k: perm(S[k]) for k in S}
ID = np.arange(N)
def compo(p, q): return p[q]
def inv(p): r = np.empty_like(p); r[p] = np.arange(len(p)); return r
def ppow(p, k):
    r = ID.copy()
    for _ in range(k): r = p[r]
    return r
def cycles(p):
    seen = np.zeros(len(p), bool); out = []
    for i in range(len(p)):
        if seen[i]: continue
        c = [i]; seen[i] = True; j = int(p[i])
        while j != i: c.append(j); seen[j] = True; j = int(p[j])
        out.append(c)
    return out
def cyctype(p, idxs=None):
    cs = cycles(p); cnt = collections.Counter(len(c) for c in cs if idxs is None or c[0] in idxs)
    return dict(sorted(cnt.items()))
def pord(p):
    o = 1
    for c in cycles(p): o = int(np.lcm(o, len(c)))
    return o
def matof(p): return R[p[[IDX[tuple(int(v) for v in I8[k])] for k in range(8)]]].T
def charp(M):
    x = sp.Symbol('x'); return sp.factor(sp.Matrix(M.tolist()).charpoly(x).as_expr())
def rand_el(gens, L=60):
    p = ID.copy()
    for _ in range(L): p = gens[random.randrange(len(gens))][p]
    return p
def sg(perms): return PermutationGroup([Permutation([int(v) for v in p]) for p in perms])
WORDS7 = [k for k in range(1, 8)]
def restrict(p, idx): m = {j: i for i, j in enumerate(idx)}; return [m[int(p[j])] for j in idx]

TH = np.array([2, 3, 4, 6, 5, 4, 3, 2]); TH7 = np.array([2, 2, 3, 4, 3, 2, 1, 0])
E7IDX = [i for i in range(N) if R[i][7] == 0 and True]
# E7 = roots of E8 with zero coefficient on node 8 (nodes 1..7)
E7IDX = [i for i in range(N) if R[i][7] == 0]
GA, GB = None, None
KA = [l['kind'] for l in ln9.RA['labels']]; KB = [(l['cls'], l['name'], l['copy']) for l in ln9.RB['labels']]
def involved(v5):
    a = set(abs(x) for x in v5)
    if all(x == 0 for x in v5): return ()
    if 5 in a: return tuple(i for i in range(5) if abs(v5[i]) == 5)
    if 4 in a: return tuple(i for i in range(5) if abs(v5[i]) == 4)
    if 3 in a: return tuple(i for i in range(5) if abs(v5[i]) == 3)
Y5 = [[int(5 * v) for v in l['yp']] for l in ln9.RA['labels']]; SET_A = [involved(y) for y in Y5]
GAUGE_A = {'gluon', 'W', 'X', 'nu^c/singlet'}

class TO(Exception): pass
def _al(s, f): raise TO()
def with_timeout(sec, fn):
    signal.signal(signal.SIGALRM, _al); signal.alarm(sec)
    try: return fn()
    except TO: return None
    finally: signal.alarm(0)

def part_seven():
    say("=" * 70); say("PART 2. Elements of order 7 in W(E8) and W(E7)")
    W8 = ln9.W_MAT.astype(np.int64); H8 = ln9.H0_MAT.astype(np.int64)
    g8 = perm(word([2, 4, 5, 6, 7, 8])); g7 = perm(word([1, 3, 4, 5, 6, 7]))
    M8 = word([2, 4, 5, 6, 7, 8]); M7 = word([1, 3, 4, 5, 6, 7])
    for nm, g, M, idx in (("g8 = s2 s4 s5 s6 s7 s8 (A6 chain 2-4-5-6-7-8) in W(E8)", g8, M8, None), ("g7 = s1 s3 s4 s5 s6 s7 (A6 chain 1-3-4-5-6-7) in W(E7)", g7, M7, E7IDX)):
        fixr = int((g == ID).sum()); ct = cyctype(g)
        nullity = 8 - np.linalg.matrix_rank(M - I8)
        say(f"{nm}: order {pord(g)}; cycle type on the 240 roots {ct}; fixed roots {fixr}; fixed space dim {nullity}; charpoly {charp(M)}")
        if idx is not None:
            say("   on the 126 roots of E7:", cyctype(g, set(idx)), "(cycle type counted over cycles starting in E7)")
        RES[nm[:2]] = dict(cycle_type=ct, fixed=fixr, nullity=int(nullity))
    # roots orthogonal to the A6 span (fixed roots)
    fx = [tuple(int(t) for t in R[i]) for i in range(N) if g8[i] == i]
    say("   fixed roots of g8 (orthogonal to the A6):", len(fx), "; they form a root system of rank", np.linalg.matrix_rank(np.array(fx)) if fx else 0)
    say("orders of the turns used: W 30, H 30, W_7 12, H_7 12, W_6 6, H_6 6, E9 hub-less 6: no power of any has order 7 (none has 7 | order): g8, g7 are powers of none of them. In E10: H_10^6 has order 7 (part 1).")
    # centralisers
    G8 = sg([SP[k] for k in range(1, 9)])
    say("|W(E8)| =", G8.order())
    cen = with_timeout(240, lambda: sg([g8]) and G8.centralizer(sg([g8])).order())
    say("|C_W(E8)(g8)| =", cen if cen is not None else "not computed (timeout 240 s)")
    G7 = sg([SP[k] for k in range(1, 8)])
    cen7 = with_timeout(240, lambda: G7.centralizer(sg([g7])).order())
    say("|W(E7)| =", G7.order(), "; |C_W(E7)(g7)| =", cen7 if cen7 is not None else "not computed")
    RES['centralisers'] = dict(W8=int(G8.order()), C8=None if cen is None else int(cen), W7=int(G7.order()), C7=None if cen7 is None else int(cen7))
    if cen: say(f"   class size in W(E8) = {int(G8.order()) // int(cen)}; with Sylow: the 7-Sylow is cyclic, normaliser/centraliser = C_6 (rational group)")
    # one class? sample random elements, take 7-parts
    sig8 = collections.Counter(); sig7 = collections.Counter()
    for _ in range(4000):
        p = rand_el([SP[k] for k in range(1, 9)], 40); o = pord(p)
        if o % 7 == 0: q = ppow(p, o // 7); sig8[tuple(sorted(cyctype(q).items()))] += 1
        p = rand_el([SP[k] for k in range(1, 8)], 40); o = pord(p)
        if o % 7 == 0: q = ppow(p, o // 7); sig7[tuple(sorted(cyctype(q).items()))] += 1
    say("random elements of W(E8) with 7 | order: cycle types of their 7-parts:", dict(sig8)); say("random elements of W(E7): ", dict(sig7))
    RES['sample7'] = dict(W8=len(sig8), W7=len(sig7))
    # --- labels
    say("\nLabels: rings of seven of g8 (representative) and 1500 conjugates; reading A (kinds of the tick's frame, places) and B (old labels: class/name, copy)")
    TH_ = np.array([2, 3, 4, 6, 5, 4, 3, 2]); GAM = np.array([1, 2, 2, 3, 2, 2, 1, 1]); A4 = I8[3]
    close = dict(theta=TH_, gamma=GAM, alpha4=A4)
    def ring_stats(p, verbose=False):
        rings = [c for c in cycles(p) if len(c) == 7]; fixed = [c[0] for c in cycles(p) if len(c) == 1]
        st = dict(n_rings=len(rings), fixed=len(fixed))
        sA = collections.Counter(); sB = collections.Counter(); genA = collections.Counter(); genB = collections.Counter(); bits = collections.Counter(); kindsA = collections.Counter(); kindsB = collections.Counter(); matA = 0; matB = 0
        for c in rings:
            ka = tuple(sorted(KA[i] for i in c)); sA[len(set(ka))] += 1
            for i in c: kindsA[KA[i]] += 1; kindsB[(KB[i][0] if not str(KB[i][0]).startswith('matter') else 'matter:' + str(KB[i][1]))] += 1
            if all(KA[i] not in GAUGE_A for i in c):
                matA += 1; genA[len(set(p_ for i in c for p_ in SET_A[i]))] += 1
            if all(str(KB[i][0]).startswith('matter') for i in c):
                matB += 1; genB[(len(set(abs(KB[i][2]) for i in c)), len(set(KB[i][1] for i in c)))] += 1
            for nm, v in close.items():
                vals = tuple(sorted(int(R[i] @ C @ v) for i in c)); z = sum(1 for t in vals if t == 0)
                bits[(nm, z)] += 1
        st.update(kinds_per_ringA=dict(sA), matter_rings_A=matA, places_per_matter_ringA=dict(genA), matter_rings_B=matB, cb=dict(genB))
        return st, kindsA, kindsB, bits
    st, kA, kB, bits = ring_stats(g8)
    say("representative g8:", {k: v for k, v in st.items()})
    say("  kinds on the rings (A):", dict(kA)); say("  classes on the rings (B):", dict(kB))
    say("  bits: <root, closing root> over each ring: number of zero entries z in the ring (alpha share z/7, omega share (7-z)/7):", {f"{k[0]}:z={k[1]}": v for k, v in sorted(bits.items())})
    rA = collections.Counter(); rB = collections.Counter(); bz = collections.defaultdict(collections.Counter); kindsets = collections.Counter(); genAll = collections.Counter(); genBAll = collections.Counter(); matr = [0, 0, 0]
    allkA = set(); allkB = set()
    gens = [SP[k] for k in range(1, 9)]
    for t in range(1500):
        h = rand_el(gens, 40); p = h[g8[inv(h)]]
        s2, a2, b2, bits2 = ring_stats(p)
        allkA |= set(a2); allkB |= set(b2)
        for k, v in bits2.items(): bz[k[0]][k[1]] += v
        for k, v in s2['kinds_per_ringA'].items(): rA[k] += v
        for k, v in s2['places_per_matter_ringA'].items(): genAll[k] += v
        for k, v in s2['cb'].items(): genBAll[k] += v
        matr[0] += s2['matter_rings_A']; matr[1] += s2['matter_rings_B']; matr[2] += s2['n_rings']
        kindsets[tuple(sorted(a2))] += 0
    say("1500 conjugates: total 7-rings", matr[2], "; of them all-matter in A", matr[0], "; all-matter in B", matr[1])
    say("  kinds (A) ever on a ring of seven:", sorted(allkA)); say("  classes (B) ever on a ring of seven:", sorted(map(str, allkB)))
    say("  distinct kinds per ring (A):", dict(rA)); say("  places touched per all-matter ring (A):", dict(genAll)); say("  (number of copies, number of names) per all-matter ring (B):", dict(genBAll))
    say("  zeros z in the ring pattern, per closing root:", {k: dict(v) for k, v in bz.items()})
    RES['labels'] = dict(rep=st, conj_rings=matr, kindsA=sorted(allkA))

# ------------------------------------------------------------------ braiding
def ident(gens):
    Gr = sg(gens); o = int(Gr.order()); info = dict(order=o)
    if o <= 20000:
        els = {tuple(range(N))}; fr = [tuple(range(N))]
        gt = [tuple(int(v) for v in g) for g in gens]
        while fr:
            nw = []
            for e in fr:
                for g in gt:
                    k = tuple(g[i] for i in e)
                    if k not in els: els.add(k); nw.append(k)
            fr = nw
        ords = collections.Counter(); 
        for e in els: ords[pord(np.array(e))] += 1
        cen = sum(1 for e in els if all(tuple(g[i] for i in e) == tuple(e[i] for i in g) for g in gt))
        info.update(orders=dict(sorted(ords.items())), centre=cen, derived=int(Gr.derived_subgroup().order()))
    return info
def part_braid():
    say("=" * 70); say("PART 3. Do clocks of seven braid?  a b a = b a b for conjugates of a = g8 (all of the one class)")
    g8 = perm(word([2, 4, 5, 6, 7, 8])); gens = [SP[k] for k in range(1, 9)]
    for (nm, a) in (("E8 order 7", g8),):
        hits = []; t0 = time.time(); seen_tr = 0
        for t in range(200000):
            L = random.randint(1, 8) if t % 2 == 0 else 40
            h = rand_el(gens, L); b = h[a[inv(h)]]
            ab = a[b]
            if (ab[a] == b[ab]).all() and not (a == b).all(): hits.append(b)
        say(f"{nm}: 200000 random conjugates b (half by words of length <= 8, half by 40): a b a = b a b for {len(hits)} ({time.time()-t0:.0f} s)")
        ids = collections.Counter()
        for b in hits[:300]:
            ids[str(ident([a, b]))] += 1
            if len(ids) > 6: break
        for k, v in ids.items(): say("   group <a,b>:", k, "x", v)
        RES['braid_E8'] = dict(hits=len(hits), groups=dict(ids))
        # also (a, b^-1), a b^2 style check: is b^-1 braiding when b does?
        if hits: say("   for the first hit: b^-1 also braids with a:", bool((lambda b: (lambda ab: (ab[a] == b[ab]).all())(a[inv(b)]))(hits[0])) if False else "see group above")
    # E10
    say("\nE10: clocks of the hub-less turn H_10 (order 42): a = H^6 (7), H^14 (3), H^21 (2) with conjugates b = M a M^-1, M a word in the ten reflections")
    G10 = cart(10); H10 = wordM(G10, hubless(10)); Sg = [Sm(G10, k) for k in range(1, 11)]; I10 = np.eye(10, dtype=np.int64)
    def mpow(M, k): return np.linalg.matrix_power(M, k)
    for p, k in ((7, 6), (3, 14), (2, 21)):
        a = mpow(H10, k); assert mord(a) == p
        hits = []
        # first the hub reflection partner
        b0 = Sg[3] @ a @ Sg[3]; say(f"   p={p}: s_4 a s_4 braids with a: {bool((a @ b0 @ a == b0 @ a @ b0).all())}")
        for t in range(120000):
            M = I10.copy(); L = random.randint(1, 9)
            for _ in range(L): M = Sg[random.randrange(10)] @ M
            Mi = M.copy()   # M is an involution-product; inverse = reversed word; use adjugate via int inverse
            Minv = np.rint(np.linalg.inv(M.astype(float))).astype(np.int64)
            b = M @ a @ Minv
            if (a @ b @ a == b @ a @ b).all() and not (a == b).all(): hits.append(b)
        say(f"   p={p}: {len(hits)} of 120000 short-word conjugates braid with a")
        res = collections.Counter()
        for b in hits[:40]:
            # group order by BFS, cap 20000
            gens2 = [a, b]; els = {I10.tobytes()}; fr = [I10]; cap = 20000
            while fr and len(els) <= cap:
                nw = []
                for e in fr:
                    for g in gens2:
                        k = g @ e; kb = k.tobytes()
                        if kb not in els: els.add(kb); nw.append(k)
                fr = nw
            res[len(els) if len(els) <= cap else f">{cap}"] += 1
        say(f"   p={p}: orders of <a,b> over the first {min(40, len(hits))} hits:", dict(res))
        RES[f'braid_E10_p{p}'] = dict(hits=len(hits), orders=dict(res))

# ------------------------------------------------------------------ three, five, seven
def part_triple():
    say("=" * 70); say("PART 4a. Three, five, seven together (E8, on the 240 roots; abstractly in S_8)")
    TH7_ = np.array([2, 2, 3, 4, 3, 2, 1, 0]); S7th = refl(TH7_)
    W7 = word([4, 2, 3, 5, 1, 6, 7, 0], S7th); assert mord(W7, 100) == 12
    W8 = ln9.W_MAT.astype(np.int64)
    a3 = perm(np.linalg.matrix_power(W7, 4)); a5 = perm(np.linalg.matrix_power(W8, 6)); a7 = perm(word([2, 4, 5, 6, 7, 8]))
    say("orders:", pord(a3), pord(a5), pord(a7), "; cycle types on 240:", cyctype(a3), cyctype(a5), cyctype(a7))
    std3 = perm(word([1, 3])); std5 = perm(word([5, 6, 7, 8])); std7 = perm(word([1, 3, 4, 5, 6, 7]))
    say("same cycle types as the A2, A4, A6 Coxeter elements (3-, 5-, 7-cycles of S_8 = W(A7), A7 = nodes 1,3,4,5,6,7,8):", cyctype(std3) == cyctype(a3), cyctype(std5) == cyctype(a5), cyctype(std7) == cyctype(a7))
    say("charpolys equal as well:", charp(matof(a3)) == charp(matof(std3)), charp(matof(a5)) == charp(matof(std5)), charp(matof(a7)) == charp(matof(std7)))
    WE8 = 696729600
    for nm, gs in (("<W7^4, W^6>", [a3, a5]), ("<W7^4, g7>", [a3, a7]), ("<W^6, g7>", [a5, a7]), ("<W7^4, W^6, g7>", [a3, a5, a7])):
        o = int(sg(gs).order()); say(f"   {nm}: order {o}" + (" = |W(E8)|" if o == WE8 else f" (index {WE8 // o if WE8 % o == 0 else 'not integral'} in W(E8))"))
    gens = [SP[k] for k in range(1, 9)]; best = collections.Counter(); 
    for t in range(150):
        h = rand_el(gens, 40); b = h[a7[inv(h)]]; o = int(sg([a3, a5, b]).order()); best[o] += 1
    say("   <W7^4, W^6, g'> over 150 random conjugates g' of g7: orders", dict(sorted(best.items())), "(minimum is a lower bound of what a common smaller set would give)")
    # abstract S_8
    t3 = Permutation([1, 2, 0, 3, 4, 5, 6, 7]); t5 = Permutation([0, 1, 2, 4, 5, 6, 7, 3]); t7 = Permutation([1, 2, 3, 4, 5, 6, 0, 7])
    say("S_8 on the eight objects (nodes 1,3,4,5,6,7,8 swap neighbours): 3-cycle (0 1 2), 5-cycle (3..7), 7-cycle (0..6 fixing 7):")
    for nm, gs in (("3,5", [t3, t5]), ("3,7", [t3, t7]), ("5,7", [t5, t7]), ("3,5,7", [t3, t5, t7])):
        Gr = PermutationGroup(gs); say(f"   <{nm}> in S_8: order {Gr.order()} (A_8 = 20160, S_8 = 40320), transitive {Gr.is_transitive()}")
    G57 = [std3, std5, std7]; say("   the same three words as permutations of the 240 roots generate a group of order", int(sg(G57).order()))
    # on the five places
    say("on the five places: S_5 has order 120, not divisible by 7: no element of order 7 acts (so the places carry only 3 and 5 and 2, 4 = the storeys' 2, 3 and the pentagon).")
    # the row of seven (CRY-852): S_7 on E_1..E_7
    f3 = Permutation([1, 2, 0, 3, 4, 5, 6]); c7 = Permutation([1, 2, 3, 4, 5, 6, 0]); five = Permutation([0, 1, 3, 4, 5, 6, 2])
    say("row of seven (CRY-852, S_7): family cycle (E1 E2 E3), 7-cycle of nodes 7..12, 5-cycle: <3,7> order", PermutationGroup([f3, c7]).order(), "= A_7 (2520) by Jordan: transitive of prime degree with a 3-cycle; <3,5,7> order", PermutationGroup([f3, c7, five]).order())
    RES['triple'] = dict(note='see out.txt')

# ------------------------------------------------------------------ rungs (machinery COPIED from run 1875 shape.py, V0 only)
PAIRS = list(itertools.combinations(range(5), 2)); INF = 99
QCH = [l['Q'] for l in ln9.RA['labels']]
NEG = np.array([IDX[tuple(-int(v) for v in r)] for r in R])
def build_rung_data():
    SUMIDX = np.full((N, N), -1, dtype=np.int64)
    for h in range(N):
        for x in range(N):
            k = IDX.get(tuple(int(v) for v in (R[x] + R[h])))
            if k is not None: SUMIDX[h, x] = k
    AH = np.zeros((N, N, N), dtype=np.float32)
    for h in range(N):
        for x in range(N):
            if SUMIDX[h, x] >= 0: AH[h, x, SUMIDX[h, x]] = 1.0
    ups = collections.defaultdict(list); upc = collections.defaultdict(list); dQ = collections.defaultdict(list); ddc = collections.defaultdict(list)
    ec = collections.defaultdict(list); Lm = collections.defaultdict(list)
    for i in range(N):
        k, s_, q = KA[i], SET_A[i], QCH[i]
        if k == 'Q' and q == Fr(2, 3): ups[s_[0]].append(i)
        if k == 'u^c': upc[s_[0]].append(i)
        if k == 'Q' and q == Fr(-1, 3): dQ[s_[0]].append(i)
        if k == 'd^c': ddc[s_].append(i)
        if k == 'e^c': ec[s_[0]].append(i)
        if k == 'L' and q == -1: Lm[s_].append(i)
    NEUT = {p: [i for i in range(N) if KA[i] in ('L', 'Lbar') and QCH[i] == 0 and SET_A[i] == p] for p in PAIRS}
    assert all(len(v) == 2 for v in NEUT.values())
    return AH, ups, upc, dQ, ddc, ec, Lm, NEUT
def dist_matrix(AH, S_idx, maxn=12):
    A = np.zeros((N, N), dtype=np.float32)
    for h in S_idx: A += AH[h]
    A = (A > 0).astype(np.float32)
    Dm = np.full((N, N), INF, dtype=np.int64); Dm[np.eye(N, dtype=bool)] = 0
    cur = np.eye(N, dtype=np.float32)
    for k in range(1, maxn + 1):
        nxt = ((cur @ A) > 0)
        new = nxt & (Dm == INF)
        if not new.any(): break
        Dm[new] = k; cur = nxt.astype(np.float32)
    return Dm
def group_table(Dm, rows, cols, rk, ck):
    T = np.full((len(rk), len(ck)), INF, dtype=np.int64)
    for i, r in enumerate(rk):
        for j, c in enumerate(ck):
            ra = rows.get(r, []); cb = cols.get(c, [])
            if ra and cb: T[i, j] = Dm[np.ix_(ra, [NEG[b] for b in cb])].min()
    return T
CACHE = Path('/private/tmp/the assistant-501/<local-path>')
def rung_tables():
    if CACHE.exists():
        z = np.load(CACHE); return z['up'], z['down'], z['lep']
    AH, ups, upc, dQ, ddc, ec, Lm, NEUT = build_rung_data()
    UP = np.zeros((1023, 5, 5), dtype=np.int64); DN = np.zeros((1023, 5, 10), dtype=np.int64); LP = np.zeros((1023, 5, 10), dtype=np.int64)
    for mask in range(1, 1024):
        S_ = [PAIRS[i] for i in range(10) if mask >> i & 1]
        Dm = dist_matrix(AH, [h for p in S_ for h in NEUT[p]])
        UP[mask - 1] = group_table(Dm, ups, upc, range(5), range(5)); DN[mask - 1] = group_table(Dm, dQ, ddc, range(5), PAIRS); LP[mask - 1] = group_table(Dm, ec, Lm, range(5), PAIRS)
    np.savez(CACHE, up=UP, down=DN, lep=LP); return UP, DN, LP

def gdist_oddwalk(S_):
    adj = [[] for _ in range(5)]
    for a, b in S_: adj[a].append(b); adj[b].append(a)
    OW = np.full((5, 5), INF)
    for u in range(5):
        dist = {(u, 0): 0}; fr = [(u, 0)]
        while fr:
            nw = []
            for (v, par) in fr:
                for w in adj[v]:
                    k = (w, 1 - par)
                    if k not in dist: dist[k] = dist[(v, par)] + 1; nw.append(k)
            fr = nw
        for v in range(5):
            if (v, 1) in dist: OW[u, v] = dist[(v, 1)]
    return OW
def incidence_dists(S_, B=4):
    """BFS in Z^5 (box |x_i| <= B): steps +-(e_i + e_j) for each link {i,j} in S; returns dist array indexed by coords+B"""
    side = 2 * B + 1; dist = np.full((side,) * 5, -1, dtype=np.int16); dist[(B,) * 5] = 0
    fr = np.array([[B] * 5]); k = 0
    steps = []
    for (i, j) in S_:
        v = np.zeros(5, dtype=int); v[i] = v[j] = 1; steps += [v, -v]
    while len(fr):
        k += 1; nw = []
        for v in steps:
            c = fr + v; ok = ((c >= 0) & (c < side)).all(1); c = c[ok]
            if len(c) == 0: continue
            fresh = dist[tuple(c.T)] < 0; c = c[fresh]
            if len(c): dist[tuple(c.T)] = k; nw.append(c)
        fr = np.unique(np.concatenate(nw), axis=0) if nw else np.zeros((0, 5), dtype=int)
        if len(fr): dist[tuple(fr.T)] = k
    return dist
def part_rungs():
    say("=" * 70); say("PART 4b. Rungs of run 1875 (tick's frame, V0, reading A) against the link graph; machinery copied from run 1875's shape.py")
    UP, DN, LP = rung_tables()
    say("tables over all 1023 link sets: up values", dict(collections.Counter(UP.flatten().tolist())), "; down values", dict(collections.Counter(DN.flatten().tolist())), "; down == lepton:", bool((DN == LP).all()))
    sets = [[PAIRS[i] for i in range(10) if (m + 1) >> i & 1] for m in range(1023)]
    OWa = np.array([gdist_oddwalk(S_) for S_ in sets])
    # rule 1: shortest odd walk between the two places of the needed link
    bad = collections.Counter(); tot = collections.Counter()
    for m in range(1023):
        for p in range(5):
            for q in range(5):
                tot['up'] += 1; bad['up'] += int(UP[m, p, q] != OWa[m, p, q])
            for j, T in enumerate(PAIRS):
                if p in T: continue
                Tc = tuple(x for x in range(5) if x != p and x not in T)
                tot['down, p not in T'] += 1; bad['down, p not in T'] += int(DN[m, p, j] != OWa[m, Tc[0], Tc[1]])
    say("RULE 1: rung = length of the shortest ODD walk in the link graph between the two places of the needed link (up: {p,q}, with p = q the shortest odd closed walk through p; down, p not in T: Tc = places outside {p} + T). Mismatches:", {k: f"{bad[k]} of {tot[k]}" for k in tot})
    # rule 2: integer combination of link vectors e_i + e_j with least total weight: target t(p,T)
    mism = collections.Counter(); tot2 = collections.Counter(); ex2 = {}
    for m in range(1023):
        dist = incidence_dists(sets[m])
        def lookup(t):
            if any(abs(int(c)) > 4 for c in t): return INF
            d = int(dist[tuple(int(c) + 4 for c in t)]); return INF if d < 0 else d
        for p in range(5):
            for q in range(5):
                t = np.zeros(5, dtype=int); t[p] += 1; t[q] += 1
                tot2['up'] += 1
                if lookup(t) != UP[m, p, q]: mism['up'] += 1; ex2.setdefault('up', (sets[m], p, q, lookup(t), int(UP[m, p, q])))
            for j, T in enumerate(PAIRS):
                t = np.ones(5, dtype=int); t[p] -= 1; t[T[0]] -= 1; t[T[1]] -= 1
                key = 'down, p in T' if p in T else 'down, p not in T'; tot2[key] += 1
                if lookup(t) != DN[m, p, j]: mism[key] += 1; ex2.setdefault(key, (sets[m], p, T, lookup(t), int(DN[m, p, j])))
    say("RULE 2: rung = least sum of |c_l| with sum_l c_l (e_i + e_j) = t, over the links l = {i,j} in S (a walk with alternating signs; steps +-(e_i+e_j) in Z^5), target t = e_p + e_q (up) and t = (1,1,1,1,1) - e_p - e_T1 - e_T2 (down and lepton; for p in T this is e_R-sum - e_p, R = the three places outside T). No root condition is imposed. Mismatches:", {k: f"{mism[k]} of {tot2[k]}" for k in tot2}, "; first examples", ex2)
    RES['rung_rule'] = dict(rule1_bad=dict(bad), rule2_bad=dict(mism), totals=dict(tot2))
    say("PARITY: every step changes the coordinate sum of the vector by +-2, and every target has coordinate sum 2 (e_p + e_q: 2; (1,..,1) - three e: 2); so n(+1) - n(-1) = 1 and n = 2 n(-1) + 1 is odd. Odd rungs are this parity; it is the same as: the linear functional 'sum of the five coordinates' / 2 changes by 1 per Higgs step and is 1 on every mass pair.")
    # exceptions to the coordinator's candidate rules (Petersen / line graph distances)
    def pgraph(kind):
        A = np.zeros((10, 10), int)
        for i, a in enumerate(PAIRS):
            for j, b in enumerate(PAIRS):
                if i != j and ((len(set(a) & set(b)) == 0) if kind == 'P' else (len(set(a) & set(b)) == 1)): A[i, j] = 1
        d = np.full((10, 10), 99); np.fill_diagonal(d, 0); d[A == 1] = 1
        for k in range(10):
            for i in range(10):
                for j in range(10): d[i, j] = min(d[i, j], d[i, k] + d[k, j])
        return d
    for kind, nm in (('P', 'Petersen (adjacent when disjoint)'), ('L', 'line graph of K5 (adjacent when sharing a place)')):
        dd = pgraph(kind); bad_ = 0; n_ = 0
        for m in range(1023):
            for p in range(5):
                for j, T in enumerate(PAIRS):
                    if p in T: continue
                    Tc = tuple(x for x in range(5) if x != p and x not in T); jt = PAIRS.index(Tc)
                    d = min(dd[jt][PAIRS.index(s)] for s in sets[m]); pred = INF if d >= 99 else 1 + 2 * d
                    n_ += 1; bad_ += int(pred != DN[m, p, j])
        say(f"   candidate '1 + 2 x distance in {nm} from the needed link Tc to the nearest switched-on link' (down, p not in T): wrong for {bad_} of {n_}; diameter 2 gives at most 5, so it cannot give 7")
    say("   count of (set, cell) with rung 7: up", int((UP == 7).sum()), ", down", int((DN == 7).sum()), "; rung 7 sets (down) ", int(sum(1 for m in range(1023) if 7 in DN[m])), "; (up)", int(sum(1 for m in range(1023) if 7 in UP[m])))
    # what rung 3, 5, 7 mean as odd closed walks (up diagonal): shortest odd cycle through p / out-and-back
    def odd_structure(S_, p):
        adj = {i: set() for i in range(5)}
        for a, b in S_: adj[a].add(b); adj[b].add(a)
        # shortest odd closed walk through p = 2 d(p, C) + (shortest odd cycle length through its nearest vertex), report triangle/pentagon + tail
        return OWa[PAIRS.index(S_[0]) * 0, p, p]
    kinds = collections.Counter()
    for m in range(1023):
        S_ = sets[m]
        for p in range(5):
            r = UP[m, p, p]
            if r >= 99: continue
            has_tri = any(all(tuple(sorted(e)) in set(S_) for e in ((a, b), (b, c), (a, c))) for a, b, c in itertools.combinations(range(5), 3))
            kinds[(int(r), 'triangle in graph' if has_tri else 'no triangle (a pentagon)')] += 1
    say("   up diagonal (shortest odd closed walk through p), by rung and whether a triangle is in the graph:", dict(sorted(kinds.items())))
    # examples: one set for each of rung 3, 5 (pentagon), 5 (triangle + pendant), 7
    def describe(m, p):
        S_ = sets[m]; adj = collections.defaultdict(list)
        for a, b in S_: adj[a].append(b); adj[b].append(a)
        tri = [t for t in itertools.combinations(range(5), 3) if all(tuple(sorted(e)) in set(S_) for e in itertools.combinations(t, 2))]
        cyc5 = len(S_) >= 5 and any(all(tuple(sorted((c[i], c[(i + 1) % 5]))) in set(S_) for i in range(5)) for c in itertools.permutations(range(5)) if c[0] == 0)
        return f"links {S_}; triangles {tri}; contains a 5-cycle {cyc5}; degrees {[len(adj[i]) for i in range(5)]}"
    shown = set()
    for m in range(1023):
        S_ = sets[m]
        for p in range(5):
            r = int(UP[m, p, p])
            if r in (3, 5, 7) and len(S_) <= 5:
                tri = any(all(tuple(sorted(e)) in set(S_) for e in itertools.combinations(t, 2)) for t in itertools.combinations(range(5), 3))
                key = (r, tri)
                if key in shown: continue
                shown.add(key); say(f"   example rung {r} at (Q_{p}, u^c_{p}): {describe(m, p)}")
    # generation triple: three places 0,1,2, the lightest down-type term of each: rungs
    say("\nthe down-type states of the three places 0,1,2: the least rung over the ten pairs T of each place (state p = ten at p)")
    trip = collections.Counter(); sets357 = []
    for m in range(1023):
        mins = tuple(int(DN[m, p].min()) for p in (0, 1, 2)); trip[tuple(sorted(mins))] += 1
        if sorted(mins) == [3, 5, 7]: sets357.append(m)
    say("   multisets of the three least rungs:", dict(sorted(trip.items())))
    say("   link sets where the three generations have least rungs 3, 5, 7:", len(sets357))
    # any three places (all five): sets with distinct least rungs 3, 5, 7 at some three places
    cnt = 0
    for m in range(1023):
        mins = sorted(int(DN[m, p].min()) for p in range(5))
        if {3, 5, 7} <= set(mins): cnt += 1
    say("   link sets where the five places' least down rungs include 3, 5 and 7:", cnt)
    # the 3 x 3 down table of the triple {0,1,2} (run 1875): ten at g, five-bar on T = triple minus g'
    TRc = [PAIRS.index(tuple(x for x in (0, 1, 2) if x != g)) for g in (0, 1, 2)]
    diag357 = []; any357 = []
    for m in range(1023):
        d3 = DN[m][np.ix_([0, 1, 2], TRc)]
        if sorted(int(d3[g, g]) for g in range(3)) == [3, 5, 7]: diag357.append(m)
        if {3, 5, 7} <= set(d3.flatten().tolist()): any357.append(m)
    say("   3 x 3 down table d3[g, g'] (ten at g, five-bar on triple minus g'): sets whose diagonal is a permutation of (3,5,7):", len(diag357), "; sets whose table contains 3, 5 and 7 somewhere:", len(any357))
    for m in any357[:9]:
        d3 = DN[m][np.ix_([0, 1, 2], TRc)]; S_ = sets[m]
        tri = [t for t in itertools.combinations(range(5), 3) if all(tuple(sorted(e)) in set(S_) for e in itertools.combinations(t, 2))]
        say(f"      links {S_}; triangles {tri}; d3 rows {d3.tolist()}")
    # lone cases: rung 7 down cells, what odd walk
    ex7 = [(m, p, j) for m in range(1023) for p in range(5) for j in range(10) if DN[m, p, j] == 7][:3]
    for m, p, j in ex7: say(f"   a rung-7 down term: links {sets[m]}, ten at {p}, five-bar on {PAIRS[j]}, target t = {[int(x) for x in (np.ones(5, dtype=int) - np.eye(5, dtype=int)[p] - np.eye(5, dtype=int)[PAIRS[j][0]] - np.eye(5, dtype=int)[PAIRS[j][1]])]}")
    RES['rung_family'] = dict(n_357_gen=len(sets357), n_357_five=cnt, diag357=len(diag357), any357=len(any357))
    if cnt:
        shownf = 0
        for m in range(1023):
            mins = [int(DN[m, p].min()) for p in range(5)]
            if {3, 5, 7} <= set(mins):
                say(f"   {sets[m]}: least down rung per place {mins}; odd closed walks (diagonal) {[int(OWa[m, p, p]) for p in range(5)]}"); shownf += 1
                if shownf >= 6: break
    # (c) E7, places
    part_places()

def part_places():
    say("=" * 70); say("PART 4c. The five places: group of the storeys' clocks, the square and the triangle")
    G5 = {'tick (01234)': (1, 2, 3, 4, 0), "E7 clock of three (012)": (1, 2, 0, 3, 4), "E6 clock of two (12)": (0, 2, 1, 3, 4), "E7 other clock (14)": (0, 4, 2, 3, 1)}
    Gr = PermutationGroup([Permutation(list(v)) for v in G5.values()]); say("group generated on the five places:", Gr.order(), "(S_5 = 120)")
    sq = Permutation([2, 1, 3, 4, 0]); sq_inv = ~sq   # 0->2, 2->3, 3->4, 4->0 : the square (0 2 3 4)
    sq = Permutation([[0, 2, 3, 4]], size=5); tri = Permutation([[0, 1, 2]], size=5)
    say("square (0 2 3 4) on the places complementary to the chord {0,2}: order", sq.order(), "; in the group:", Gr.contains(sq), "; triangle (0 1 2): order", tri.order(), "; in the group:", Gr.contains(tri))
    # shortest word in the generators
    gens = {k: Permutation(list(v)) for k, v in G5.items()}; names = list(gens)
    seen = {Permutation(list(range(5))): ""}; fr = [Permutation(list(range(5)))]; word_ = None
    while fr and word_ is None:
        nw = []
        for e in fr:
            for nm, g in gens.items():
                k = g * e   # apply e then g
                if k not in seen:
                    seen[k] = seen[e] + " " + nm.split()[0] + nm.split()[1][:1] if False else seen[e] + ("|" + nm); nw.append(k)
                    if k == sq or k == ~sq and word_ is None: word_ = seen[k]
        fr = nw
    say("   shortest word giving the square (0 2 3 4) or its inverse (as applied first to last):", word_.strip('|').split('|') if word_ else None)
    for a_, b_, nm in ((tri, sq, "triangle x square"), (sq, tri, "square x triangle")):
        pr = a_ * b_; say(f"   {nm}: cycle structure {pr.cycle_structure}, order {pr.order()} (S_5 has no element of order 7; the largest order is 6)")
    # E8 classes: the 4-cycle's class (Coxeter of A3 in the turning A4) against the powers of the storeys' turns
    TH6 = np.array([1, 2, 2, 3, 2, 1, 0, 0]); TH7 = np.array([2, 2, 3, 4, 3, 2, 1, 0])
    W6 = word([4, 2, 3, 5, 1, 6, 0], refl(TH6)); W7 = word([4, 2, 3, 5, 1, 6, 7, 0], refl(TH7)); W8 = ln9.W_MAT.astype(np.int64); H8 = ln9.H0_MAT.astype(np.int64)
    H6 = word([2, 3, 5, 1, 6]); H7 = word([2, 3, 5, 1, 6, 7])
    a3c = sp.factor(sp.Matrix(word([1, 3, 4]).tolist()).charpoly(sp.Symbol('x')).as_expr())
    say("   charpoly of a Coxeter element of A3 (the 4-cycle of S_5 in W(E8)):", a3c)
    found = []
    for nm, M in (("W6", W6), ("H6", H6), ("W7", W7), ("H7", H7), ("W8", W8), ("H8", H8)):
        o = mord(M, 100)
        for k in range(1, o):
            if o // np.gcd(o, k) == 4:
                found.append((f"{nm}^{k}", str(charp(np.linalg.matrix_power(M, k)))))
    say("   powers of order 4 of the storeys' turns and their charpolys:", found)
    say("   equal to the A3 class?", [n for n, c in found if c == str(a3c)])
    RES['places'] = dict(order=int(Gr.order()), word=word_)
    say("\n3 + 4 = 7: undecided/different. What is true: (i) in S_5 the triangle (0 1 2) and the square (0 2 3 4) both lie in the group the clocks generate, but the 4-cycle is not a power of any storey's turn (their order-4 powers are the A3 + A1 class, not A3); (ii) a product of a 3-cycle and a 4-cycle sharing two places is a permutation of five places, order at most 6, and has no 7; (iii) in the link graph the 7 of rung 7 is a closed walk: triangle (3) plus a there-and-back along two links (2 x 2); that is a walk length in the graph, not a set of seven objects cycled by an element of order 7, and E10's seven is the latter (a Coxeter element of A_6 on seven vectors, order 7).")

if __name__ == '__main__':
    for p in PARTS:
        if p == 'e10': part_e10()
        elif p == 'seven': part_seven()
        elif p == 'braid': part_braid()
        elif p == 'triple': part_triple()
        elif p == 'rungs': part_rungs()
    (D / 'out.txt').write_text('\n'.join(OUT) + '\n')
    (D / 'results.json').write_text(json.dumps(RES, indent=1, default=str))
