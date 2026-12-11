"""Run 1954: 'the chi present at a pixel are that pixel's mirrors'.  AN EXPLORATION; item 1 is plain mathematics.

Exact integers throughout; sympy for characteristic polynomials; floats only for printed growth factors.
Conventions: src/python/physics/ (nodes 1..8 Bourbaki, node 0 = theta's reflection on E8; first listed reflection applied first;
standard order (4,2,3,5,1,6,7,8,0)); tick's-frame labels for the names of kinds.
"""
import sys
sys.dont_write_bytecode = True
import os, json, itertools, random
from collections import Counter, defaultdict
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
import numpy as np
import sympy as sp
import mpmath as mp
from physics import e8, tick, labels, hinge, spacetime

OUT = open(os.path.join(HERE, "out.txt"), "w")
RES = {}
X = sp.symbols("x")


def say(*a):
    s = " ".join(str(v) for v in a)
    print(s)
    OUT.write(s + "\n")


ROOTS, INDEX, C8, I8 = e8.ROOTS, e8.INDEX, e8.CARTAN, e8.I8
RA = e8.ROOT_ARRAY                      # 240 x 8
GRAM = RA @ C8 @ RA.T                   # 240 x 240
THETA = e8.THETA
TH_ROW = np.array(THETA, dtype=np.int64) @ C8
W = tick.tick_matrix()
ORDER = tick.STANDARD_ORDER
NODES = [tuple(int(v) for v in I8[k]) for k in range(8)] + [THETA]     # nodes 1..8 then node 0 (theta)
NODE_NAMES = ["1", "2", "3", "4", "5", "6", "7", "8", "0"]
KIND = {r: labels.tick_frame_label(r).kind for r in ROOTS}
CLASS = {r: tick.counts(r) for r in ROOTS}
FSUM = {r: tick.day_sum(r) for r in ROOTS}
REFL = [e8.reflection(r) for r in ROOTS]
CYC = {n: sp.Poly(sp.cyclotomic_poly(n, X), X) for n in range(1, 91)}
_cp_cache = {}


def charpoly(M):
    key = tuple(int(v) for v in np.asarray(M).flatten())
    if key not in _cp_cache:
        _cp_cache[key] = tuple(int(c) for c in sp.Matrix(np.asarray(M).tolist()).charpoly(X).all_coeffs())
    return _cp_cache[key]


_cyc_cache = {}


def cyc_string(cp):
    """Characteristic polynomial as a product of cyclotomic polynomials, e.g. '1.2.3.5' for Phi_1 Phi_2 Phi_3 Phi_5."""
    if cp not in _cyc_cache:
        _, facs = sp.factor_list(sp.Poly(list(cp), X).as_expr())
        out = []
        for f, m in facs:
            pf = sp.Poly(f, X)
            n = next((k for k, c in CYC.items() if c == pf), None)
            out += [str(n) if n else "(" + str(f) + ")"] * m
        _cyc_cache[cp] = ".".join(sorted(out, key=lambda s: (len(s), s)))
    return _cyc_cache[cp]


def morder(M, cap=400):
    n = M.shape[0]
    Id = np.eye(n, dtype=np.int64)
    Y = M.copy()
    for k in range(1, cap + 1):
        if (Y == Id).all():
            return k
        Y = M @ Y
    return None


def cycle_type(M):
    return tuple(sorted(Counter(len(o) for o in e8.orbits(M)).items()))


def fixdim(M):
    return M.shape[0] - sp.Matrix((M - np.eye(M.shape[0], dtype=np.int64)).tolist()).rank()


def inv(M):
    return (cyc_string(charpoly(M)), cycle_type(M))


# =========================================================================================================
say("=" * 110)
say("ITEM 1 (plain mathematics, verified exactly): two mirrors; the nine; three mirrors in a closed triple; E12")
say("=" * 110)
# (a) pairs
tab = Counter()
for i in range(240):
    for j in range(240):
        p = int(GRAM[i, j])
        if i < 6 or (i * 7 + j) % 97 == 0:
            tab[(p, morder(REFL[i] @ REFL[j]))] += 1
say("(1a) order of s_a s_b by the product <a, b> (pairs checked: %d):" % sum(tab.values()))
for (p, o), n in sorted(tab.items()):
    say(f"     <a,b> = {p:+d}: order {o}   ({n} pairs)")
assert set(tab) == {(-2, 1), (2, 1), (0, 2), (1, 3), (-1, 3)}
nt = 0
for i in range(240):
    a = RA[i]
    for j in np.nonzero(GRAM[i] == -1)[0]:
        b = RA[j]; c = -(a + b)
        T = REFL[i] @ REFL[j]                   # s_b first, then s_a
        assert (T @ a == b).all() and (T @ b == c).all() and (T @ c == a).all()
        Tr = REFL[j] @ REFL[i]
        assert (Tr @ a == c).all() and (Tr @ c == b).all() and (Tr @ b == a).all() and (Tr @ T == I8).all()
        nt += 1
say(f"(1a) the triangle's turn: for all {nt} ordered pairs with <a,b> = -1 and c = -(a+b): s_a s_b sends a -> b -> c -> a (a third")
say("     of a turn in the triangle's plane, the other six directions untouched); s_b s_a is the inverse turn a -> c -> b -> a.")
say("     So the order of ONE meeting of two non-perpendicular mirrors is a hand (the sense of the turn) and nothing more. P2 HOLDS (inside E8).")

# (b) the nine in all orders: constructive conjugacy
orders = tick.all_orders()
mats = {}
for o in orders:
    mats.setdefault(tuple(tick.tick_matrix(o).flatten()), o)
keys = list(mats)
kidx = {k: i for i, k in enumerate(keys)}
adj = defaultdict(set)
for k in keys:
    M = np.array(k, dtype=np.int64).reshape(8, 8)
    for s in range(9):
        k2 = tuple((e8.S[s] @ M @ e8.S[s]).flatten())
        if k2 in kidx:
            adj[kidx[k]].add(kidx[k2])
seen, stack = {0}, [0]
while stack:
    u = stack.pop()
    for v in adj[u]:
        if v not in seen:
            seen.add(v); stack.append(v)
say(f"(1b) the nine: {len(orders)} orders give {len(keys)} distinct matrices; joined by conjugation with single node reflections")
say(f"     (s_k M s_k again one of them): one connected family of {len(seen)}: all conjugate, constructively (reproduces CRY-1039, CRY-1560).")
assert len(seen) == len(keys) == 256
RES["item1_nine"] = dict(orders=len(orders), distinct=len(keys), connected=len(seen))

# (c) closed triple inside E8
cnt = 0
for i in range(0, 240, 7):
    for j in np.nonzero(GRAM[i] == -1)[0]:
        k = INDEX[tuple(int(v) for v in -(RA[i] + RA[j]))]
        sa, sb, sc = REFL[i], REFL[j], REFL[k]
        assert (sa @ sb @ sc == sb).all() and (sb @ sc @ sa == sc).all() and (sc @ sa @ sb == sa).all()
        assert (sc @ sb @ sa == sb).all() and (sa @ sc @ sb == sc).all() and (sb @ sa @ sc == sa).all()
        cnt += 1
say(f"(1c) three mirrors in a closed triple a + b + c = 0 inside E8 ({cnt} triples checked): s_a s_b s_c = s_b: the product of the")
say("     three is ONE reflection, the middle one (order 2, fixed space of dimension 7). The six orders give s_a, s_b, s_c, each for an")
say("     order and its reverse: no winding, no translation; the three are conjugate. A cycle of three mirrors in E8 collapses to a mirror.")

# (d) E12
N12 = 12
C12 = np.array(spacetime.cartan(N12), dtype=np.int64)
I12 = np.eye(N12, dtype=np.int64)


def to_e12(a, c):
    v12 = -c[3]; v11 = v12 - c[2]; v10 = v11 - c[1]; v9 = v10 - c[0]
    return np.array([a[i] + v9 * THETA[i] for i in range(8)] + [v9, v10, v11, v12], dtype=np.int64)


def ip12(u, v):
    return int(u @ C12 @ v)


def refl12(r):
    assert ip12(r, r) == 2
    return I12 - np.outer(r, r @ C12)


LINKS = [np.array(v, dtype=np.int64) for v in spacetime.null_links(12)]
E4 = [tuple(int(i == j) for j in range(4)) for i in range(4)]
Z4 = (0, 0, 0, 0)
Z8 = (0,) * 8
for i in range(4):
    assert (to_e12(Z8, E4[i]) == LINKS[i]).all()
assert all(ip12(LINKS[i], LINKS[j]) == (0 if i == j else -1) for i in range(4) for j in range(4))
W12 = I12.copy()
for k in (4, 2, 3, 5, 1, 6, 7, 8, 9, 10, 11, 12):
    W12 = refl12(I12[k - 1]) @ W12
cp12 = charpoly(W12)
say("\n(1d) E12 (E8 + the four null links): the continued tick W_12: characteristic polynomial",
    sp.factor(sp.Poly(list(cp12), X).as_expr()))


_rho_cache = {}


def rho_of(cp, dps=25):
    """largest eigenvalue modulus from the exact characteristic polynomial: cyclotomic factors give 1; the rest by nroots."""
    if cp in _rho_cache:
        return _rho_cache[cp]
    _, facs = sp.factor_list(sp.Poly(list(cp), X).as_expr())
    best = mp.mpf(1)
    for f, m in facs:
        pf = sp.Poly(f, X)
        if any(c == pf for c in CYC.values()):
            continue
        for r in pf.nroots(n=dps, maxsteps=500):
            best = max(best, mp.mpf(str(sp.Abs(r))))
    _rho_cache[cp] = best
    return best


RHO0 = rho_of(cp12)
say(f"     growth factor of the empty pixel: {mp.nstr(RHO0, 12)}")
assert abs(RHO0 - mp.mpf("1.2612309611")) < 1e-9


def unipotent_info(G, kmax=12):
    """smallest k with (G^k - 1) nilpotent, and its nilpotency index; None if no such k <= kmax."""
    n = G.shape[0]
    Id = np.eye(n, dtype=object)
    Go = G.astype(object)
    P = Id
    for k in range(1, kmax + 1):
        P = Go.dot(P)
        Nn = P - Id
        Q = Nn
        for idx in range(1, n + 1):
            if not Q.any():
                return k, idx
            Q = Q.dot(Nn)
    return None


a, b = np.array(NODES[0]), np.array(NODES[2])            # a_1, a_3: product -1
c = -(a + b)
say("     three roots of E12 with sum ZERO:")
for name, trip in (("(a,0), (b,0), (-a-b,0)", [(a, Z4), (b, Z4), (c, Z4)]),
                   ("(a,n_1), (b,-n_1), (-a-b,0)", [(a, E4[0]), (b, (-1, 0, 0, 0)), (c, Z4)]),
                   ("(a,n_1), (b,n_2 - n_1), (-a-b,-n_2)", [(a, E4[0]), (b, (-1, 1, 0, 0)), (c, (0, -1, 0, 0))])):
    rs = [to_e12(tuple(v), x) for v, x in trip]
    ok = all(ip12(r, r) == 2 for r in rs)
    if not ok:
        say(f"       {name}: not three roots (norms {[ip12(r, r) for r in rs]})"); continue
    G = refl12(rs[0]) @ refl12(rs[1]) @ refl12(rs[2])
    say(f"       {name}: sum zero {bool((sum(rs) == 0).all())}; products {[ip12(rs[i], rs[j]) for i, j in ((0, 1), (1, 2), (0, 2))]};"
        f" order of the product {morder(G)}; equals the middle reflection: {bool((G == refl12(rs[1])).all())}")
say("     by hand: three vectors of norm 2 with sum zero have mutual products -1 and span a positive plane (A2) in ANY lattice:")
say("     their reflections generate a group of six; the product of the three is a reflection. A closed triple never translates.")
say("     three roots, all products -1, INDEPENDENT (Gram determinant 0: their sum is a null vector): 'closed up to one link':")
RES["item1_E12_triples"] = {}
for i in range(4):
    rs = [to_e12(tuple(a), Z4), to_e12(tuple(b), Z4), to_e12(tuple(c), E4[i])]
    assert all(ip12(r, r) == 2 for r in rs) and all(ip12(rs[p], rs[q]) == -1 for p, q in ((0, 1), (1, 2), (0, 2)))
    assert (sum(rs) == LINKS[i]).all()
    G = refl12(rs[0]) @ refl12(rs[1]) @ refl12(rs[2])
    Gr = refl12(rs[2]) @ refl12(rs[1]) @ refl12(rs[0])
    uni = unipotent_info(G)
    G2 = G @ G
    # what G^2 does: v -> v + (translation) ; show on a root (d, 0) not perpendicular
    d = to_e12(NODES[3], Z4)
    mv = G2 @ d - d
    say(f"       (a,0), (b,0), (-a-b, n_{i + 1}): sum = n_{i + 1}; order of the product: {morder(G)} (None = not finite up to 400);"
        f" char. poly as cyclotomics {cyc_string(charpoly(G))}; (G^k - 1) nilpotent first at k = {uni[0]} with index {uni[1]};"
        f" same char. poly for the reversed order: {charpoly(G) == charpoly(Gr)}; G Gr = 1: {bool((G @ Gr == I12).all())}")
    RES["item1_E12_triples"][f"n_{i + 1}"] = dict(order=morder(G), cyc=cyc_string(charpoly(G)), unipotent=uni)
    if i == 0:
        # the square is a translation along the link: G^2 v = v + <v, t> n - ... : show the displacement of the level
        for nm, v in (("(a_4, 0)", d), ("(a_1, 0)", rs[0]), ("(a_2, 0)", to_e12(NODES[1], Z4)), ("n_2", LINKS[1])):
            mvv = G2 @ v - v
            say(f"         G^2 on {nm}: moved by {tuple(int(t) for t in mvv)}; is a multiple of n_1: "
                f"{bool(np.linalg.matrix_rank(np.array([mvv, LINKS[0]], dtype=float)) <= 1)}; <moved, n_1> = {ip12(mvv, LINKS[0])}")
say("     So with the third root one link away the three mirrors form an affine triangle: the product has infinite order (a reflection")
say("     with a slide along its mirror; its square is a translation: something moves along the link). The reversed order is its inverse:")
say("     inside the group of these three mirrors (affine A2) the two are NOT conjugate (the slide's direction is no root direction and")
say("     the group of six has no -1): two classes, the two windings: a hand. (Whether E12's larger group joins them: not decided here.)")

say("     pairs of roots at E12 beyond products 0, +-1:")
RES["item1_E12_pairs"] = {}
for name, r1, r2 in (("(a,0), (-a,n_1)", to_e12(tuple(a), Z4), to_e12(tuple(-a), E4[0])),
                     ("(a,n_1), (-a,n_2)", to_e12(tuple(a), E4[0]), to_e12(tuple(-a), E4[1])),
                     ("(a,n_1), (b,n_2)", to_e12(tuple(a), E4[0]), to_e12(tuple(b), E4[1])),
                     ("(a,0), (b,n_1)", to_e12(tuple(a), Z4), to_e12(tuple(b), E4[0]))):
    assert ip12(r1, r1) == 2 and ip12(r2, r2) == 2
    G = refl12(r1) @ refl12(r2)
    p = ip12(r1, r2)
    rho = rho_of(charpoly(G))
    say(f"       {name}: product {p:+d}; order {morder(G)}; largest eigenvalue modulus {mp.nstr(rho, 10)}"
        f"{'  (phi^4 = %s)' % mp.nstr(((1 + mp.sqrt(5)) / 2) ** 4, 10) if abs(p) == 3 else ''}; unipotent: {unipotent_info(G)}")
    RES["item1_E12_pairs"][name] = dict(product=p, order=morder(G), rho=float(rho))
say("     So at E12 two mirrors at different pixels need not be 'perpendicular or a triangle': product -2 is a translation (infinite")
say("     order, no growth), product of size 3 a boost. P2 as stated (a hand, nothing more) is E8's; between pixels more happens.")

# =========================================================================================================
say("\n" + "=" * 110)
say("ITEM 2: one more mirror inside E8: W_b = W s_b for each of the 240 roots b (machine side, exact)")
say("=" * 110)
say("By hand: inserting b before letter i of the word gives W s_(A_i^-1 b) (A_i = the first i letters): a position only renames the root.")
say("By hand: W s_(W b) = W (W s_b) W^-1 and s_(-b) = s_b: the class of W_b depends only on b's ring under W, up to sign.")
# check the insertion identity on a sample
for bi in (0, 17, 101, 200):
    for pos in range(10):
        M = I8.copy(); A = I8.copy()
        for q, k in enumerate(ORDER):
            if q == pos:
                M = REFL[bi] @ M
            M = e8.S[k] @ M
            if q < pos:
                A = e8.S[k] @ A
        if pos == 9:
            M = REFL[bi] @ M
            A = W
        Ainv = np.rint(np.linalg.inv(A)).astype(np.int64)
        b2 = tuple(int(v) for v in Ainv @ RA[bi])
        assert (M == W @ REFL[INDEX[b2]]).all()
say("   (insertion identity checked on 4 roots x 10 positions.)")

rings = tick.rings()
ring_of = {}
for ri, ring in enumerate(rings):
    for r in ring:
        ring_of[r] = ri
pair_id = {}
for r in ROOTS:
    pair_id[r] = min(ring_of[r], ring_of[e8.neg(r)])
pairs = sorted(set(pair_id.values()))
say(f"   rings of W: {len(rings)}; up to sign: {len(pairs)} families of mirrors")

# degree pattern
DEG = {}
for r in ROOTS:
    pr = [e8.inner(r, n) for n in NODES]
    DEG[r] = (sum(1 for p in pr if p != 0), tuple(pr))
degc = Counter(DEG[r][0] for r in ROOTS)
perp = Counter(9 - DEG[r][0] for r in ROOTS)
say("   number of the nine nodes a root b does NOT commute with (products nonzero): count of roots:", sorted(degc.items()))
is_node = {r for r in ROOTS if any(abs(p) == 2 for p in DEG[r][1])}
tree = [r for r in ROOTS if DEG[r][0] == 1 and r not in is_node]
say(f"   b is plus or minus one of the nine (the same mirror twice): {len(is_node)} roots; enlarged diagram a TREE (b joined to exactly one node,"
    f" not itself a node): {len(tree)} roots")
tk = Counter((NODE_NAMES[[i for i, p in enumerate(DEG[r][1]) if p != 0][0]], KIND[r], CLASS[r]) for r in tree)
say("     tree cases by (node joined, kind, class):", sorted(tk.items()))
degkind = defaultdict(Counter)
for r in ROOTS:
    degkind[KIND[r]][DEG[r][0]] += 1
say("   by kind (tick's frame): {number of nodes not commuted with: roots}:")
for k in sorted(degkind):
    say(f"     {k:14s} {dict(sorted(degkind[k].items()))}")

ROWS = {}
Racol = RA.T.copy()
for bi, b in enumerate(ROOTS):
    Wb = W @ REFL[bi]
    D = morder(Wb)
    cur = Racol.copy()
    zero = np.zeros(240, dtype=np.int64)
    ssum = np.zeros(240, dtype=np.int64)
    P = I8.copy()
    for t in range(D):
        g = TH_ROW @ cur
        zero += (g == 0)
        ssum += g
        cur = Wb @ cur
    assert (cur == Racol).all()
    om = [Fr(int(D - z), D) for z in zero]
    mean = sum(om) / 240
    var = sum((o - mean) ** 2 for o in om) / 240
    dist = tuple(sorted(Counter(om).items()))
    ROWS[b] = dict(D=D, cyc=cyc_string(charpoly(Wb)), fix=fixdim(Wb), ct=cycle_type(Wb), mean=mean, var=var, dist=dist,
                   om_b=om[bi], om_theta=om[INDEX[THETA]], daysum_zero=bool((ssum == 0).all()),
                   nz_daysum=int((ssum != 0).sum()), maxabs_daysum=int(np.abs(ssum).max()),
                   N_mean=sum((1 - o) / o for o in om if o != 0) / 240, n_om0=sum(1 for o in om if o == 0))
assert all(ROWS[b]["mean"] == Fr(19, 40) for b in ROOTS)
say("\n   CHECK (predicted): the mean share of dots over the 240 roots is 19/40 for every b (alpha 21/40): the pixel's mean clock")
say("   N = 21/19 is UNCHANGED by any chi present. (Any step permutes the 240; 114 of them have a nonzero product with theta.)")
var0 = None
# empty pixel reference
om0 = [Fr(CLASS[r][1], 30) for r in ROOTS]
var0 = sum((o - Fr(19, 40)) ** 2 for o in om0) / 240
N0 = sum((1 - o) / o for o in om0) / 240
say(f"   empty pixel: order 30, classes of dot share {sorted(Counter(om0).items())}; spread (variance of omega over the 240) = {var0} = {float(var0):.5f};"
    f" mean over roots of the root's own clock E/Q = {N0} = {float(N0):.4f}")

say("\n   TABLE by family of mirrors (a ring of W with its opposite). Columns: roots | kinds | class (E,Q) of b | |f(b)| | nodes not commuted with |")
say("   order of W_b | char. poly (cyclotomic indices) | fixed dim | rings of W_b on roots | all day sums zero | spread of omega (min..max over the family)")
say("   | distinct class distributions in the family | omega of b itself | omega of theta")
TABLE = []
for pid in pairs:
    fam = [r for r in ROOTS if pair_id[r] == pid]
    kinds = Counter(KIND[r] for r in fam)
    cls = sorted(set(CLASS[r] for r in fam))
    af = sorted(set(abs(FSUM[r]) for r in fam))
    degs = sorted(set(DEG[r][0] for r in fam))
    invs = set((ROWS[r]["D"], ROWS[r]["cyc"], ROWS[r]["fix"], ROWS[r]["ct"]) for r in fam)
    assert len(invs) == 1, "class not constant on a family?"
    D, cyc, fx, ct = next(iter(invs))
    vs = sorted(set(ROWS[r]["var"] for r in fam))
    dists = set(ROWS[r]["dist"] for r in fam)
    dz = set(ROWS[r]["daysum_zero"] for r in fam)
    omb = sorted(set(ROWS[r]["om_b"] for r in fam))
    omt = sorted(set(ROWS[r]["om_theta"] for r in fam))
    row = dict(n=len(fam), kinds=dict(kinds), cls=cls, absf=af, degs=degs, D=D, cyc=cyc, fix=fx, ct=ct, daysum_zero=sorted(dz),
               var=(float(vs[0]), float(vs[-1])), ndist=len(dists), om_b=[str(o) for o in omb], om_theta=[str(o) for o in omt],
               has_node=any(r in is_node for r in fam))
    TABLE.append(row)
TABLE.sort(key=lambda r: (r["absf"], r["D"], r["cyc"]))
for r in TABLE:
    say(f"   {r['n']:3d} | {r['kinds']} | {r['cls']} | {r['absf']} | {r['degs']} | order {r['D']} | {r['cyc']} | fix {r['fix']} | {dict(r['ct'])} |"
        f" zero {r['daysum_zero']} | var {r['var'][0]:.5f}..{r['var'][1]:.5f} | {r['ndist']} dist. | om_b {r['om_b']} | om_theta {r['om_theta']}"
        f"{'  [contains a node]' if r['has_node'] else ''}")
RES["item2_table"] = [{k: (str(v) if not isinstance(v, (int, float, bool, list, dict)) else v) for k, v in r.items()} for r in TABLE]

classes = defaultdict(list)
for r in TABLE:
    classes[(r["D"], r["cyc"], r["fix"], r["ct"])].append(r)
say(f"\n   distinct (order, char. poly, fixed dim, rings on roots) over the {len(TABLE)} families: {len(classes)}")
ordc = Counter()
for b in ROOTS:
    ordc[(ROWS[b]["D"], ROWS[b]["cyc"], ROWS[b]["fix"])] += 1
say("   orders that occur: (order, char. poly, fixed dim): number of roots b")
for k, n in sorted(ordc.items()):
    say(f"     order {k[0]:3d}  cyclotomics {k[1]:22s} fix {k[2]}   {n:3d} roots")
fixpred = all((ROWS[b]["fix"] == 2) == (FSUM[b] == 0) and ROWS[b]["fix"] in (0, 2) for b in ROOTS)
say(f"   fixed dimension is 2 exactly when f(b) = 0, else 0 (predicted): {fixpred}")
say(f"   b = theta gives order {ROWS[THETA]['D']}, cyclotomics {ROWS[THETA]['cyc']} (predicted: E8's Coxeter element, 30)")
dsz = Counter((FSUM[b] == 0, ROWS[b]["daysum_zero"]) for b in ROOTS)
say(f"   all day sums zero under W_b, against f(b) = 0: {{(f(b)=0, all day sums zero): roots}} = {dict(dsz)}")
nzs = Counter((ROWS[b]["D"], ROWS[b]["nz_daysum"], ROWS[b]["maxabs_daysum"]) for b in ROOTS if FSUM[b] == 0)
say(f"   for f(b) = 0: (order, roots with a nonzero day sum, largest |day sum|): {dict(nzs)}")
# which orders by kind
ok = defaultdict(Counter)
for b in ROOTS:
    ok[KIND[b]][ROWS[b]["D"]] += 1
say("   order of W_b by kind of b:")
for k in sorted(ok):
    say(f"     {k:14s} {dict(sorted(ok[k].items()))}")
okc = defaultdict(Counter)
for b in ROOTS:
    okc[CLASS[b]][ROWS[b]["D"]] += 1
say("   order of W_b by class of counts of b:")
for k in sorted(okc):
    say(f"     {k}  {dict(sorted(okc[k].items()))}")
okd = defaultdict(Counter)
for b in ROOTS:
    okd[DEG[b][0]][ROWS[b]["D"]] += 1
say("   order of W_b by the number of nodes b does not commute with:")
for k in sorted(okd):
    say(f"     {k}  {dict(sorted(okd[k].items()))}")
# is the order a function of the product pattern's simple statistics?  <b, theta> and f(b)
okt = defaultdict(Counter)
for b in ROOTS:
    okt[(abs(FSUM[b]))][ROWS[b]["D"]] += 1
say("   order of W_b by |f(b)|:")
for k in sorted(okt):
    say(f"     |f| = {k}  {dict(sorted(okt[k].items()))}")
# spread by kind
say("   spread of omega over the 240 under W_b (empty pixel %.5f): by kind of b: min, mean, max; share of b with a larger spread" % float(var0))
for k in sorted(ok):
    vs = [ROWS[b]["var"] for b in ROOTS if KIND[b] == k]
    say(f"     {k:14s} {float(min(vs)):.5f} {float(sum(vs) / len(vs)):.5f} {float(max(vs)):.5f}   larger: {sum(1 for v in vs if v > var0)}/{len(vs)}"
        f"  equal: {sum(1 for v in vs if v == var0)}")
say("   mean over the 240 roots of each root's own clock E/Q under W_b (empty pixel %.4f; roots with no dot left out): by kind of b: min, mean, max; roots with no dot at all" % float(N0))
for k in sorted(ok):
    vs = [ROWS[b]["N_mean"] for b in ROOTS if KIND[b] == k]
    z = sorted(set(ROWS[b]["n_om0"] for b in ROOTS if KIND[b] == k))
    say(f"     {k:14s} {float(min(vs)):.4f} {float(sum(vs) / len(vs)):.4f} {float(max(vs)):.4f}   roots with omega = 0: {z}")
say("   omega of the chi b itself under W_b against its empty-pixel share Q/30: (kind, Q/30) -> set of new shares")
ob = defaultdict(set)
for b in ROOTS:
    ob[(KIND[b], str(Fr(CLASS[b][1], 30)))].add(str(ROWS[b]["om_b"]))
for k in sorted(ob):
    say(f"     {k}: {sorted(ob[k])}")
say("   omega of the reader's root theta under W_b (empty pixel 8/15): values over all b:",
    sorted(Counter(str(ROWS[b]['om_theta']) for b in ROOTS).items()))
# the tree cases: all orientations conjugate?
if tree:
    b = tree[0]
    j = [i for i, p in enumerate(DEG[b][1]) if p != 0][0]
    node = [1, 2, 3, 4, 5, 6, 7, 8, 0][j]
    edges = [(0, 8), (8, 7), (7, 6), (6, 5), (5, 4), (4, 3), (4, 2), (3, 1), (9, node)]
    Sx = list(e8.S) + [REFL[INDEX[b]]]
    found = {}
    for orient in itertools.product((0, 1), repeat=9):
        succ = {n: [] for n in range(10)}; indeg = {n: 0 for n in range(10)}
        for (u, v), s in zip(edges, orient):
            p, q = (u, v) if s == 0 else (v, u)
            succ[p].append(q); indeg[q] += 1
        out, ready = [], sorted(n for n in indeg if indeg[n] == 0)
        while ready:
            n = ready.pop(0); out.append(n)
            for m in succ[n]:
                indeg[m] -= 1
                if indeg[m] == 0:
                    ready.append(m)
            ready.sort()
        M = I8.copy()
        for k in out:
            M = Sx[k] @ M
        found[tuple(M.flatten())] = 1
    ks = list(found); kix = {k: i for i, k in enumerate(ks)}
    adj = defaultdict(set)
    for k in ks:
        M = np.array(k, dtype=np.int64).reshape(8, 8)
        for s in range(10):
            k2 = tuple((Sx[s] @ M @ Sx[s]).flatten())
            if k2 in kix:
                adj[kix[k]].add(kix[k2])
    seen, stack = {0}, [0]
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if v not in seen:
                seen.add(v); stack.append(v)
    say(f"   a tree case (b = {b}, kind {KIND[b]}, joined to node {node}): the 512 orientations of the ten-node tree give {len(ks)} distinct steps,")
    say(f"   joined by single-mirror conjugations into one family of {len(seen)}: all orders of the ten conjugate (the classical theorem, verified).")
    RES["item2_tree"] = dict(b=b, node=node, distinct=len(ks), connected=len(seen))

# =========================================================================================================
say("\n" + "=" * 110)
say("ITEM 3: two more mirrors b and c inside E8")
say("=" * 110)
rng = random.Random(1954)
for p in (0, -1, 1):
    st = Counter(); same = Counter(); ords = Counter()
    prs = [(i, j) for i in range(240) for j in range(240) if GRAM[i, j] == p and i != j]
    for i, j in rng.sample(prs, 400):
        X1 = W @ REFL[i] @ REFL[j]; X2 = W @ REFL[j] @ REFL[i]
        eq = bool((X1 == X2).all())
        i1, i2 = inv(X1), inv(X2)
        st[(eq, i1 == i2)] += 1
        ords[morder(X1)] += 1
    say(f"   <b,c> = {p:+d} (400 random pairs): (W s_b s_c = W s_c s_b, same char. poly and rings): {dict(st)}; orders of W s_b s_c: {dict(sorted(ords.items()))}")
    RES[f"item3_p{p}"] = dict(stat={str(k): v for k, v in st.items()}, orders=dict(ords))
say("   (odd elements again: three mirrors past... W s_b s_c has the parity of W: fixed space of odd dimension.)")
# all positions for chosen pairs
def insert_two(bi, ci, pb, pc, b_first):
    """word of the nine with s_b inserted before letter pb and s_c before letter pc (9 = after the last); if pb == pc, b_first decides."""
    M = I8.copy()
    for q in range(10):
        ins = []
        if pb == q:
            ins.append(("b", bi))
        if pc == q:
            ins.append(("c", ci))
        if len(ins) == 2 and not b_first:
            ins.reverse()
        for _, idx in ins:
            M = REFL[idx] @ M
        if q < 9:
            M = e8.S[ORDER[q]] @ M
    return M


def positions_table(bi, ci, name):
    invs = Counter(); mats_ = set()
    for pb in range(10):
        for pc in range(10):
            for bf in ((True, False) if pb == pc else (True,)):
                M = insert_two(bi, ci, pb, pc, bf)
                mats_.add(tuple(M.flatten()))
                invs[(morder(M), cyc_string(charpoly(M)))] += 1
    say(f"   {name}: 110 placements give {len(mats_)} distinct steps; (order, cyclotomics): placements:")
    for k, n in sorted(invs.items()):
        say(f"        order {k[0]:3d} {k[1]:20s} x {n}")
    RES["item3_" + name.split(":")[0]] = {f"{k[0]}|{k[1]}": n for k, n in invs.items()}


ia1, ia2, ia3 = INDEX[NODES[0]], INDEX[NODES[1]], INDEX[NODES[2]]
# choose named roots: a left doublet L and a right e^c with product -1
Ls = [r for r in ROOTS if KIND[r] == "L"]
Es = [r for r in ROOTS if KIND[r] == "e^c"]
trip = None
for l in Ls:
    for e in Es:
        if e8.inner(l, e) == -1:
            h = tuple(-(x + y) for x, y in zip(l, e))
            trip = (l, e, h); break
    if trip:
        break
l, e, h = trip
say(f"   a left and right partner with the root joining them: L = {l}, e^c = {e}, third = -(L + e^c) = {h}: kind {KIND[h]}, class {CLASS[h]}, f = {FSUM[h]}")
kinds3 = Counter()
for l2 in Ls:
    for e2 in Es:
        if e8.inner(l2, e2) == -1:
            kinds3[KIND[tuple(-(x + y) for x, y in zip(l2, e2))]] += 1
say(f"   kinds of the third root over all (L, e^c) with product -1: {dict(kinds3)}")
positions_table(INDEX[l], INDEX[e], "L_and_ec: L and e^c (product -1)")
perp = next(r for r in ROOTS if e8.inner(r, l) == 0 and KIND[r] == "Q")
positions_table(INDEX[l], INDEX[perp], "L_and_Q_perp: L and a perpendicular Q (product 0)")
plus = next(r for r in ROOTS if e8.inner(r, l) == 1 and KIND[r] == "Q")
positions_table(INDEX[l], INDEX[plus], "L_and_Q_plus: L and a Q with product +1")
positions_table(INDEX[l], INDEX[e8.neg(l)], "L_and_minusL: a chi with its opposite (the same mirror twice)")
X3 = W @ REFL[INDEX[l]] @ REFL[INDEX[e]] @ REFL[INDEX[h]]
say(f"   the closed triple L, e^c, third all present, in this order: W s_L s_ec s_third = W s_ec: {bool((X3 == W @ REFL[INDEX[e]]).all())}: "
    f"order {morder(X3)}: three mirrors closing a triangle act as ONE mirror (the middle one in the order).")
tri = Counter()
for perm in itertools.permutations([INDEX[l], INDEX[e], INDEX[h]]):
    M = W @ REFL[perm[0]] @ REFL[perm[1]] @ REFL[perm[2]]
    tri[(morder(M), cyc_string(charpoly(M)))] += 1
say(f"   the six orders of the triple (adjacent, before the nine): (order, cyclotomics): {dict(tri)}")
RES["item3_triple"] = {f"{k[0]}|{k[1]}": n for k, n in tri.items()}

# =========================================================================================================
say("\n" + "=" * 110)
say("ITEM 4: at E12 (the tick carried there through the wall, CRY-1572): the step W_12 with one more mirror (b, x)")
say("=" * 110)
say("   mirror r = (b, 0) at the origin pixel, or (b, n_i) at the neighbouring pixel x = n_i; step G = W_12 s_r; growth factor = largest")
say(f"   eigenvalue modulus (floats from the exact characteristic polynomial); the empty pixel: {mp.nstr(RHO0, 10)}.")
PIX = [("0", Z4)] + [(f"n_{i + 1}", E4[i]) for i in range(4)]
G4 = {}
cps = {}
for pname, c4 in PIX:
    for b in ROOTS:
        r = to_e12(b, c4)
        G = W12 @ refl12(r)
        cps[(pname, b)] = charpoly(G)
rho_cache = {}
for k, cp in cps.items():
    if cp not in rho_cache:
        rho_cache[cp] = rho_of(cp, 20)
    G4[k] = rho_cache[cp]
say(f"   distinct characteristic polynomials over the 5 x 240 mirrors: {len(rho_cache)}")
eps = mp.mpf("1e-9")
RES["item4"] = {}
for pname, _ in PIX:
    vals = [G4[(pname, b)] for b in ROOTS]
    lg = sum(1 for v in vals if v > RHO0 + eps); sm = sum(1 for v in vals if v < RHO0 - eps); eq = 240 - lg - sm
    one = sum(1 for v in vals if abs(v - 1) < eps)
    say(f"   mirror at pixel {pname:4s}: larger {lg}, smaller {sm}, equal {eq}; no growth (factor 1): {one}; min {mp.nstr(min(vals), 8)}, max {mp.nstr(max(vals), 8)},"
        f" distinct values {len(set(mp.nstr(v, 12) for v in vals))}; mean of ln {mp.nstr(sum(mp.log(v) for v in vals) / 240, 6)} (empty {mp.nstr(mp.log(RHO0), 6)})")
    RES["item4"][pname] = dict(larger=lg, smaller=sm, equal=eq, one=one, min=float(min(vals)), max=float(max(vals)))
say("   by kind of b: pixel: min / mean / max of the growth factor; (larger, smaller, equal, no growth)")
for k in sorted(set(KIND.values())):
    for pname, _ in PIX[:2]:
        vals = [G4[(pname, b)] for b in ROOTS if KIND[b] == k]
        lg = sum(1 for v in vals if v > RHO0 + eps); sm = sum(1 for v in vals if v < RHO0 - eps)
        one = sum(1 for v in vals if abs(v - 1) < eps)
        say(f"     {k:14s} at {pname:4s}: {mp.nstr(min(vals), 6)} / {mp.nstr(sum(vals) / len(vals), 6)} / {mp.nstr(max(vals), 6)}   ({lg}, {sm}, {len(vals) - lg - sm}, {one})")
say("   by day sum f(b), mirror at the origin pixel: f: roots, min / mean / max, values")
for f in sorted(set(FSUM.values())):
    vals = [G4[("0", b)] for b in ROOTS if FSUM[b] == f]
    dv = sorted(set(mp.nstr(v, 7) for v in vals), key=float)
    say(f"     f = {f:+d}: {len(vals):3d} roots: {mp.nstr(min(vals), 6)} / {mp.nstr(sum(vals) / len(vals), 6)} / {mp.nstr(max(vals), 6)}   {len(dv)} values"
        f"{' ' + str(dv) if len(dv) <= 8 else ''}")
# functions of what?
def is_function_of(keyf, pname):
    d = defaultdict(set)
    for b in ROOTS:
        d[keyf(b)].add(mp.nstr(G4[(pname, b)], 12))
    return all(len(v) == 1 for v in d.values()), len(d)


for nm, kf in (("f(b)", lambda b: FSUM[b]), ("class of counts", lambda b: CLASS[b]), ("the bit <b, theta>", lambda b: e8.inner(b, THETA)),
               ("ring of W", lambda b: ring_of[b]), ("ring up to sign", lambda b: pair_id[b]),
               ("products with nodes 8 and 0 (p_8, <b,theta>)", lambda b: (DEG[b][1][7], DEG[b][1][8])),
               ("products with the nine nodes", lambda b: DEG[b][1])):
    say(f"   is the growth factor (mirror at the origin) a function of {nm}: {is_function_of(kf, '0')}; at n_1: {is_function_of(kf, 'n_1')}")
# correlation with f and with |f|
import math
for pname, _ in PIX[:2]:
    xs = [float(mp.log(G4[(pname, b)])) for b in ROOTS]
    for nm, ys in (("f", [FSUM[b] for b in ROOTS]), ("|f|", [abs(FSUM[b]) for b in ROOTS]), ("Q/30 of b", [CLASS[b][1] / 30 for b in ROOTS]),
                   ("<b,theta>", [e8.inner(b, THETA) for b in ROOTS])):
        mx, my = sum(xs) / 240, sum(ys) / 240
        cov = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
        den = math.sqrt(sum((x - mx) ** 2 for x in xs) * sum((y - my) ** 2 for y in ys))
        say(f"   correlation of ln(growth factor) with {nm} (mirror at {pname}): {cov / den if den else float('nan'):+.3f}")
# b = -b same mirror?  check symmetric
say("   (s_r = s_(-r): at the origin b and -b give the same step; at n_i the mirrors (b, n_i) and (-b, n_i) differ.)")
# a few named
for nm, b in (("theta", THETA), ("-theta", e8.neg(THETA)), ("a_1", NODES[0]), ("a_4 (hub)", NODES[3]), ("a_8", NODES[7]), ("u_2 (W)", (1, 2, 2, 3, 2, 2, 1, 1))):
    say(f"     {nm:10s} kind {KIND[b]:10s}: " + ", ".join(f"{p}: {mp.nstr(G4[(p, b)], 8)}" for p, _ in PIX))
top = sorted(ROOTS, key=lambda b: -G4[("0", b)])[:5]
say("   largest at the origin:", [(b, KIND[b], FSUM[b], mp.nstr(G4[("0", b)], 8)) for b in top])
low = sorted(ROOTS, key=lambda b: G4[("0", b)])[:5]
say("   smallest at the origin:", [(b, KIND[b], FSUM[b], mp.nstr(G4[("0", b)], 8)) for b in low])

# =========================================================================================================
say("\n" + "=" * 110)
say("ITEM 5: which mirrors are 'present'; a play of R-a and R-b for 60 ticks (whole numbers; an exploration)")
say("=" * 110)
say("   (R-c) roots by the number of the nine nodes they are perpendicular to:", sorted(perp.items()) if isinstance(perp, Counter) else "")
perpc = Counter(9 - DEG[r][0] for r in ROOTS)
say("        ", sorted(perpc.items()), "; perpendicular to all nine: 0 (the nine span the eight directions)")
RTAB = np.zeros((240, 240), dtype=np.int64)          # RTAB[m][a] = index of s_m(a)
for m in range(240):
    img = (REFL[m] @ Racol).T
    RTAB[m] = [INDEX[tuple(int(v) for v in row)] for row in img]
WT = [INDEX[e8.act(W, r)] for r in ROOTS]
DOT = [int(TH_ROW @ RA[i]) for i in range(240)]


def play(cast, variant, rule, ticks=60, order="listed", seed=0):
    """cast: list of (root index, pixel tuple).  Returns the history and the final world."""
    world = list(cast)
    rg = random.Random(seed)
    hist = []
    for t in range(ticks):
        if order == "reversed":
            world = world[::-1]
        elif order == "shuffle":
            rg.shuffle(world)
        at = defaultdict(list)
        for n, (a, x) in enumerate(world):
            at[x].append(n)
        new = [None] * len(world)
        met = 0; turned = 0
        for x, members in at.items():
            idxs = [world[n][0] for n in members]
            mir = [q for q, a in enumerate(idxs) if (rule == "R-a" or DOT[a] == 0)]
            for q, a in enumerate(idxs):
                a0 = a
                for m in mir:
                    if variant == "V2" and m == q:
                        continue
                    a = RTAB[idxs[m]][a]
                if a != a0:
                    turned += 1
                if any(GRAM[a0, idxs[m]] != 0 for m in mir if m != q):
                    met += 1
                new[members[q]] = a
        nxt = []
        for n, (a0, x) in enumerate(world):
            a = int(new[n])
            g = DOT[a]
            y = list(x); y[t % 4] += g
            nxt.append((WT[a], tuple(y)))
        world = nxt
        occ = Counter(x for _, x in world)
        hist.append(dict(t=t + 1, met=met, turned=turned, kinds=len(set(a for a, _ in world)), pixels=len(occ),
                         shared=sum(v for v in occ.values() if v > 1)))
    return hist, world


def canon(world):
    return tuple(sorted(Counter(world).items()))


A1, A2, A3 = INDEX[NODES[0]], INDEX[NODES[1]], INDEX[NODES[2]]
A13 = INDEX[tuple(-(x + y) for x, y in zip(NODES[0], NODES[2]))]
CASTS = {
    "lone a_1": [(A1, Z4)],
    "pair a_1, a_3 (product -1)": [(A1, Z4), (A3, Z4)],
    "pair a_1, a_2 (product 0)": [(A1, Z4), (A2, Z4)],
    "closed triple a_1, a_3, -(a_1+a_3)": [(A1, Z4), (A3, Z4), (A13, Z4)],
    "the nine nodes' roots": [(INDEX[n], Z4) for n in NODES],
    "all 240 at one pixel": [(i, Z4) for i in range(240)],
    "all 240 at each of five pixels (0 and the four links)": [(i, x) for x in [Z4] + E4 for i in range(240)],
}
# control: no mirrors at all
RES["item5"] = {}
for cname, cast in CASTS.items():
    say(f"\n   cast: {cname} ({len(cast)} chi)")
    # control
    world = list(cast)
    for t in range(60):
        nxt = []
        for a, x in world:
            y = list(x); y[t % 4] += DOT[a]
            nxt.append((WT[a], tuple(y)))
        world = nxt
    ctrl = canon(world)
    for rule in ("R-a", "R-b"):
        for variant in ("V1", "V2"):
            outs = {}
            h0 = None
            for oname, okw in (("listed", dict(order="listed")), ("reversed", dict(order="reversed")),
                               ("shuffle1", dict(order="shuffle", seed=1)), ("shuffle2", dict(order="shuffle", seed=2)),
                               ("shuffle3", dict(order="shuffle", seed=3))):
                h, w = play(cast, variant, rule, **okw)
                outs[oname] = canon(w)
                if oname == "listed":
                    h0 = h
            nd = len(set(outs.values()))
            tm = sum(x["met"] for x in h0); tt = sum(x["turned"] for x in h0)
            last = h0[-1]
            mid = [h0[i]["met"] for i in (0, 1, 2, 3, 4, 9, 29, 59)]
            say(f"     {rule} {variant}: count of chi {len(cast)} -> {sum(n for _, n in outs['listed'])};"
                f" chi-ticks with a non-perpendicular mirror at its pixel: {tm} of {60 * len(cast)}; turned: {tt};"
                f" at ticks 1,2,3,4,5,10,30,60: {mid}; kinds at tick 60: {last['kinds']}; pixels: {last['pixels']};"
                f" distinct outcomes over 5 orders: {nd}; same as with no mirrors: {outs['listed'] == ctrl}")
            RES["item5"][f"{cname}|{rule}|{variant}"] = dict(met=tm, turned=tt, kinds=last["kinds"], pixels=last["pixels"], outcomes=nd,
                                                             same_as_control=outs["listed"] == ctrl, met_at=mid)

# one tick, all orders, small casts: how many outcomes; is it a hand
say("\n   one application of the mirrors at one pixel (no W, no hop), all orders of the list:")
for cname in ("pair a_1, a_3 (product -1)", "pair a_1, a_2 (product 0)", "closed triple a_1, a_3, -(a_1+a_3)"):
    idxs = [a for a, _ in CASTS[cname]]
    for variant in ("V1", "V2"):
        outs = {}
        for perm in itertools.permutations(range(len(idxs))):
            res = {}
            for q in perm:
                a = idxs[q]
                for m in perm:
                    if variant == "V2" and m == q:
                        continue
                    a = int(RTAB[idxs[m]][a])
                res[q] = ROOTS[a]
            outs[perm] = tuple(res[q] for q in range(len(idxs)))
        d = set(outs.values())
        say(f"     {cname}, {variant}: {len(outs)} orders -> {len(d)} outcomes")
        for o in sorted(d):
            say(f"         {[ROOTS[i] for i in idxs]} -> {list(o)}   kinds {[KIND[r] for r in o]}")
# chain of three (a forest): a_1 - a_3 - a_4
idxs = [INDEX[NODES[0]], INDEX[NODES[2]], INDEX[NODES[3]]]
for variant in ("V1", "V2"):
    outs = set()
    for perm in itertools.permutations(range(3)):
        res = {}
        for q in perm:
            a = idxs[q]
            for m in perm:
                if variant == "V2" and m == q:
                    continue
                a = int(RTAB[idxs[m]][a])
            res[q] = a
        outs.add(tuple(sorted(res.values())))
    say(f"     chain a_1 - a_3 - a_4 (a forest), {variant}: 6 orders -> {len(outs)} outcomes as sets of roots")
# four mirrors: the nine nodes: number of outcomes for sampled orders
idxs = [INDEX[n] for n in NODES]
outs = set()
rg = random.Random(7)
for _ in range(300):
    perm = list(range(9)); rg.shuffle(perm)
    res = []
    for q in range(9):
        a = idxs[q]
        for m in perm:
            a = int(RTAB[idxs[m]][a])
        res.append(a)
    outs.add(tuple(sorted(res)))
say(f"     the nine nodes' roots as chi and mirrors (V1), 300 random orders: {len(outs)} distinct outcomes as sets (the nine form a tree: the")
say("     256 products are conjugate, but the cast is not carried along by the conjugation: the outcome differs).")

json.dump(RES, open(os.path.join(HERE, "results.json"), "w"), indent=1, default=str)
say("\nwritten: out.txt, results.json")
OUT.close()
