"""Run 1954, item 7 (added during the run): chi that ALL meet each other: roots with every mutual product -1.
Plain mathematics of lattices (exact), plus an addendum to item 2 (which classes the ten-mirror steps are).
E8 and the stack: machine side.  E10, E11, E12: lattices above the stack (no tick applied in this file).
"""
import sys
sys.dont_write_bytecode = True
import os, json, itertools
from collections import Counter, defaultdict
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
import numpy as np
import sympy as sp
from physics import e8, tick, labels, spacetime, lattice

OUT = open(os.path.join(HERE, "out7.txt"), "w")
RES = {}
X = sp.symbols("x")


def say(*a):
    s = " ".join(str(v) for v in a)
    print(s)
    OUT.write(s + "\n")


ROOTS, INDEX, C8, I8 = e8.ROOTS, e8.INDEX, e8.CARTAN, e8.I8
RA = e8.ROOT_ARRAY
GRAM = RA @ C8 @ RA.T
THETA = e8.THETA
W = tick.tick_matrix()
KIND = {r: labels.tick_frame_label(r).kind for r in ROOTS}
FSUM = {r: tick.day_sum(r) for r in ROOTS}
CYC = {n: sp.Poly(sp.cyclotomic_poly(n, X), X) for n in range(1, 91)}


def cyc_string(M):
    cp = sp.Matrix(np.asarray(M).tolist()).charpoly(X).as_expr()
    _, facs = sp.factor_list(cp)
    out = []
    for f, m in facs:
        pf = sp.Poly(f, X)
        n = next((k for k, c in CYC.items() if c == pf), None)
        out += [str(n) if n else "(" + str(f) + ")"] * m
    return ".".join(sorted(out, key=lambda s: (len(s), s)))


def signature(G):
    ev = sp.Matrix(G).eigenvals()
    pos = sum(m for v, m in ev.items() if v > 0); neg = sum(m for v, m in ev.items() if v < 0); zero = sum(m for v, m in ev.items() if v == 0)
    return pos, neg, zero


# ---------------------------------------------------------------------------------------------------------
say("=" * 110)
say("ITEM 7 (a): k vectors with every mutual product -1 (plain linear algebra, exact)")
say("=" * 110)
say("  k | roots (norm 2): Gram 3 I - J: eigenvalues; signature (+, -, 0); norm of the sum || null vectors (norm 0): Gram I - J: eigenvalues; signature; norm of the sum")
RES["a"] = {}
for k in range(1, 7):
    G1 = 3 * sp.eye(k) - sp.ones(k, k)
    G0 = sp.eye(k) - sp.ones(k, k)
    e1 = dict(G1.eigenvals()); e0 = dict(G0.eigenvals())
    s1 = sum(G1); s0 = sum(G0)
    say(f"  {k} | {e1}; {signature(G1)}; sum of norm {s1} = k(3-k) || {e0}; {signature(G0)}; sum of norm {s0} = -k(k-1)")
    assert s1 == k * (3 - k) and s0 == -k * (k - 1)
    RES["a"][k] = dict(roots=dict(eig=str(e1), sig=signature(G1), sum=int(s1)), nulls=dict(eig=str(e0), sig=signature(G0), sum=int(s0)))
say("  So: two roots that meet span a positive plane and their sum is a root; three: one direction of no length (their sum, norm 0);")
say("  four: signature (3, 1), the sum time-like of norm -4; five: (4, 1), -10. Null vectors with products -1: two already give (1, 1); four give (3, 1), sum -12.")

# ---------------------------------------------------------------------------------------------------------
say("\n" + "=" * 110)
say("ITEM 7 (b): existence. E8; the stack; four perpendicular chi on the four links at E12")
say("=" * 110)
M1 = (GRAM == -1)
trip = set()
four = 0
for i in range(240):
    for j in np.nonzero(M1[i])[0]:
        if j <= i:
            continue
        common = np.nonzero(M1[i] & M1[j])[0]
        for k in common:
            assert (RA[i] + RA[j] + RA[k] == 0).all()
            trip.add(frozenset((i, int(j), int(k))))
            four += int((M1[i] & M1[j] & M1[k]).sum())
        assert len(common) == 1
say(f"  E8: pairs with product -1: {int(M1.sum()) // 2}; sets of three pairwise -1: {len(trip)} (every one a closed triple, sum zero);")
say(f"      each pair lies in exactly one; sets of four pairwise -1: {four} (by hand: the sum would have norm -4 in a positive form).")
RES["b_E8"] = dict(pairs=int(M1.sum()) // 2, triples=len(trip), fours=four)
say("  the stack (E9): a root is (a, m) = a + m delta, products are E8's: three pairwise -1 are (a, m_1), (b, m_2), (c, m_3) with a + b + c = 0, any levels:")
say("      their sum is (m_1 + m_2 + m_3) delta: EVERY integer m occurs (m = 0: a closed triple; m not 0: an affine triangle). Four: none (the form is")
say("      positive semi-definite; 3 I - J at k = 4 has a negative direction).")


def links(n):
    return [np.array(v, dtype=np.int64) for v in spacetime.null_links(n)]


def vec(n, a, c):
    """(a, x = sum c_j n_j) in E_n simple-root coordinates."""
    v = np.zeros(n, dtype=np.int64)
    v[:8] = a
    for cj, l in zip(c, links(n)):
        v += cj * l
    return v


CN = {n: np.array(spacetime.cartan(n), dtype=np.int64) for n in (9, 10, 11, 12, 13)}


def ip(n, u, v):
    return int(u @ CN[n] @ v)


def gram(n, vs):
    return [[ip(n, u, v) for v in vs] for u in vs]


def refl(n, r):
    assert ip(n, r, r) == 2
    return np.eye(n, dtype=np.int64) - np.outer(r, r @ CN[n])


# perpendicular fours in E8
lines = [r for r in ROOTS if r > e8.neg(r)]
LI = {r: i for i, r in enumerate(lines)}
LG = np.array([[e8.inner(a, b) for b in lines] for a in lines])
perp = (LG == 0)
nb = [set(np.nonzero(perp[i])[0]) for i in range(120)]
fours = []
for i in range(120):
    for j in [j for j in nb[i] if j > i]:
        cij = nb[i] & nb[j]
        for k in [k for k in cij if k > j]:
            for l in [l for l in cij & nb[k] if l > k]:
                fours.append((i, j, k, l))
frames = lattice.frames()
say(f"\n  E8: lines (a root with its opposite): 120; each perpendicular to {int(perp[0].sum())} others; sets of four mutually perpendicular lines: {len(fours)};")
say(f"      as sets of four roots (a sign for each): {16 * len(fours)}; frames of eight mutually perpendicular lines: {len(frames)} (each line in {len(frames) * 8 // 120}:")
say("      the coordinator's 135 is this last number). The quaternion fours chi, I chi, J chi, K chi on file (CRY-1434; Lean CRY-1483) are perpendicular fours.")
fr_sets = [frozenset(f) for f in frames]
# is every perpendicular four inside a frame; how many frames contain it
try:
    fl = [frozenset(LI[lines[i]] if isinstance(i, int) else i for i in f) for f in frames]
    cnt = Counter()
    for f4 in fours[:3000]:
        s4 = set(f4)
        cnt[sum(1 for f in fl if s4 <= f)] += 1
    say(f"      number of frames of eight containing a perpendicular four (first 3000 fours; physics.lattice's line numbering): {dict(cnt)}")
except Exception as ex:
    say("      (frames containing a four: not computed:", ex, ")")
RES["b_fours"] = dict(line_fours=len(fours), root_fours=16 * len(fours), frames=len(frames))

# the E12 foursome
L12 = links(12)
E4 = [tuple(int(i == j) for j in range(4)) for i in range(4)]
a4 = [lines[i] for i in fours[0]]
rs = [vec(12, a4[i], E4[i]) for i in range(4)]
G = gram(12, rs)
ssum = sum(rs)
say(f"\n  E12: four mutually perpendicular roots {a4} one on each link: Gram {G}; signature {signature(G)}; sum = (a_1+..+a_4, w): norm {ip(12, ssum, ssum)}"
    f" = {e8.inner(tuple(sum(x) for x in zip(*a4)), tuple(sum(x) for x in zip(*a4)))} + ({ip(12, sum(L12), sum(L12))})")
assert G == [[2 if i == j else -1 for j in range(4)] for i in range(4)] and ip(12, ssum, ssum) == -4
ok = 0
for f4 in fours[::37]:
    for signs in itertools.product((1, -1), repeat=4):
        aa = [tuple(s * x for x in lines[i]) for s, i in zip(signs, f4)]
        rr = [vec(12, aa[i], E4[i]) for i in range(4)]
        assert gram(12, rr) == G
        ok += 1
say(f"      checked on {ok} more fours with signs: always norm 2, products -1. Such foursomes (four perpendicular roots dealt to the four links): {16 * len(fours)} x 24 = {16 * len(fours) * 24}.")

# kinds among perpendicular fours (tick's frame); a line's kind: the pair (kind, kind of the opposite)
def lk(r):
    a, b = KIND[r], KIND[e8.neg(r)]
    return a if a == b else "/".join(sorted((a, b)))


lkind = [lk(r) for r in lines]
ms = Counter(tuple(sorted(lkind[i] for i in f)) for f in fours)
say(f"\n  kinds (tick's frame; a line named by its root and its opposite) among the {len(fours)} perpendicular fours: {len(ms)} multisets; lines by kind: {dict(Counter(lkind))}")
for m, n in ms.most_common(12):
    say(f"      {n:6d} x {m}")
same = {m: n for m, n in ms.items() if len(set(m)) == 1}
say(f"      four of one kind: {same}")
allk = sorted(set(lkind))
pairc = defaultdict(int)
for m, n in ms.items():
    for kk in set(m):
        pairc[kk] += n
say(f"      number of perpendicular fours containing each kind: {dict(pairc)}")
RES["b_kinds"] = dict(multisets=len(ms), same={str(k): v for k, v in same.items()}, top=[(list(m), n) for m, n in ms.most_common(12)])
# a root with its lepton/quark partners?  left L, right e^c and the L joining them are a closed triple (not perpendicular): item 3.
# old labels: generations
old = {r: labels.old_label(r) for r in ROOTS}
C4 = tick.turn_of_four()
gpat = Counter(); perp_gen = []
seen = set()
for r in ROOTS:
    if r in seen:
        continue
    orb = [r]
    x = e8.act(C4, r)
    while x != r:
        orb.append(x); x = e8.act(C4, x)
    seen.update(orb)
    g = tuple(sorted(e8.inner(orb[i], orb[j]) for i in range(len(orb)) for j in range(i + 1, len(orb))))
    gpat[(len(orb), g)] += 1
    if len(orb) == 4 and all(v == 0 for v in g):
        perp_gen.append(orb)
say("\n  (e) the turn of four C4 = s_theta s_8 s_7 on the 240 roots: (orbit length, the mutual products inside the orbit): number of orbits")
for k, n in sorted(gpat.items()):
    say(f"      length {k[0]}, products {k[1]}: {n} orbits")
say(f"      orbits of four that are mutually perpendicular: {len(perp_gen)}")
for orb in perp_gen[:6]:
    say(f"         {[(old[r].kind, old[r].generation, KIND[r], FSUM[r]) for r in orb]}")
mat = labels.matter_roots()
gm = Counter()
for r in mat:
    orb = tick.generations(r)
    gm[tuple(sorted(e8.inner(orb[i], orb[j]) for i in range(4) for j in range(i + 1, 4)))] += 1
say(f"      for the matter roots (old labels; {len(mat)} roots): mutual products of the four generations C4^i alpha: {dict(gm)}")
RES["e"] = dict(patterns={str(k): v for k, v in gpat.items()}, perp_orbits=len(perp_gen), matter={str(k): v for k, v in gm.items()})

# ---------------------------------------------------------------------------------------------------------
say("\n" + "=" * 110)
say("ITEM 7 (c): which storey first holds k roots that all meet")
say("=" * 110)
a, b = np.array((1, 0, 0, 0, 0, 0, 0, 0)), np.array((0, 0, 1, 0, 0, 0, 0, 0))
c = -(a + b)
rs10 = [vec(10, a, (0, 0)), vec(10, b, (0, 0)), vec(10, c, (1, 0)), vec(10, c, (0, 3))]
G10 = gram(10, rs10)
s10 = sum(rs10)
say(f"  E10, E8 parts NOT perpendicular: (a,0), (b,0), (c,n_1), (c,3 n_2) with a + b + c = 0: Gram {G10}; signature {signature(G10)}; norm of the sum {ip(10, s10, s10)}")
assert G10 == [[2 if i == j else -1 for j in range(4)] for i in range(4)]
say("     So four roots that pairwise meet exist ALREADY AT E10 (predicted against the coordinator's hint): 'four that all meet' alone does not force E12.")
# are they real roots of E10 (in the orbit of the simple roots)?  reduce by simple reflections to a simple root
def to_simple(n, r, cap=4000):
    r = r.copy()
    for _ in range(cap):
        if (r < 0).all() or ((r <= 0).all() and (r != 0).any()):
            r = -r
        if sorted(r.tolist()) == [0] * (n - 1) + [1]:
            return True
        p = r @ CN[n]
        k = next((i for i in range(n) if p[i] > 0), None)
        if k is None:
            return False
        r = r - p[k] * np.eye(n, dtype=np.int64)[k]
    return None


say(f"     each of the four is a real root of E10 (reduced to a simple root by node reflections): {[to_simple(10, r) for r in rs10]}")
# a fifth, a sixth at E10: search among roots generated from these by a breadth-first closure
def grow(n, start, cap):
    S = [refl(n, np.eye(n, dtype=np.int64)[k]) for k in range(n)]
    seen = {tuple(int(v) for v in np.eye(n, dtype=np.int64)[k]) for k in range(n)}
    fr = list(seen)
    while fr and len(seen) < cap:
        new = []
        for r in fr:
            ra = np.array(r)
            for k in range(n):
                q = tuple(int(v) for v in S[k] @ ra)
                if q not in seen:
                    seen.add(q); new.append(q)
                    if len(seen) >= cap:
                        break
            if len(seen) >= cap:
                break
        fr = new
    return seen


pool = grow(10, None, 60000)
pool |= {tuple(-v for v in r) for r in pool}
cur = list(rs10)
while True:
    cand = [np.array(r) for r in pool if all(ip(10, np.array(r), q) == -1 for q in cur)]
    if not cand:
        break
    cur.append(cand[0])
say(f"     more at E10 (greedy, among {len(pool)} real roots near the simple ones): a set of {len(cur)} roots pairwise -1 was reached; Gram signature {signature(gram(10, cur))}")
RES["c_E10"] = dict(four=True, greedy=len(cur))
say("\n  k chi that pass each other in E8 (mutually perpendicular roots) and meet only through the pixel parts: each (a_i, x_i) is a root, so x_i is null,")
say("  and <x_i, x_j> = -1: k null vectors with Gram I - J, independent, of signature (k - 1, 1): they need a complement of rank at least k: E_(8+k).")
say("    storey | links | k | construction (a_i perpendicular, one on each link) | Gram 3I - J | signature | norm of the sum | complement")
RES["c_table"] = {}
perp_roots = a4
for n in (10, 11, 12, 13):
    k = n - 8
    if k > 4:
        # five mutually perpendicular roots
        f5 = None
        for f4 in fours:
            ext = [l for l in (nb[f4[0]] & nb[f4[1]] & nb[f4[2]] & nb[f4[3]])]
            if ext:
                f5 = [lines[i] for i in f4] + [lines[ext[0]]]; break
        pr = f5
    else:
        pr = perp_roots[:k]
    Ek = [tuple(int(i == j) for j in range(k)) for i in range(k)]
    rr = [vec(n, pr[i], Ek[i]) for i in range(k)]
    Gk = gram(n, rr)
    okg = Gk == [[2 if i == j else -1 for j in range(k)] for i in range(k)]
    ss = sum(rr)
    sig = signature(Gk)
    say(f"    E{n} | {k} | {k} | (a_i, n_i), i = 1..{k} | {okg} | {sig} | {ip(n, ss, ss)} | signature {spacetime.signature(n)}; k + 1 perpendicular chi on links: impossible (only {k} links' worth of rank)")
    RES["c_table"][n] = dict(k=k, gram_ok=okg, sig=sig, sum_norm=ip(n, ss, ss))
say("  So: two chi each on its own link all meet: a line, 1 + 1, E10, their sum a root (norm 2); three: 2 + 1, E11, the sum light-like (norm 0);")
say("  four: a tetrahedron, 3 + 1, E12, the sum time-like (norm -4); five would be 4 + 1 at E13 (norm -10). Exact, by construction and by rank.")

# ---------------------------------------------------------------------------------------------------------
say("\n" + "=" * 110)
say("ITEM 7 (d): the step of k chi that all meet: the product of their reflections")
say("=" * 110)
RES["d"] = {}
for k in (2, 3, 4, 5):
    Gk = 3 * np.eye(k, dtype=np.int64) - np.ones((k, k), dtype=np.int64)
    S = [np.eye(k, dtype=np.int64) - np.outer(np.eye(k, dtype=np.int64)[i], Gk[i]) for i in range(k)]
    cps = Counter(); mats = {}
    for perm in itertools.permutations(range(k)):
        M = np.eye(k, dtype=np.int64)
        for i in perm:
            M = S[i] @ M
        mats[perm] = M
        cps[str(sp.factor(sp.Matrix(M.tolist()).charpoly(X).as_expr()))] += 1
    M = mats[tuple(range(k))]
    cp = sp.Matrix(M.tolist()).charpoly(X)
    rts = [complex(r) for r in sp.Poly(cp.as_expr(), X).nroots(n=20)]
    rho = max(abs(r) for r in rts)
    # finite order?
    Y = M.copy(); order = None
    for q in range(1, 200):
        if (Y == np.eye(k, dtype=np.int64)).all():
            order = q; break
        Y = M @ Y
    # classes under source-to-sink moves (the diagram is complete: no two mirrors commute: the moves are the rotations of the word)
    classes = set()
    for perm in itertools.permutations(range(k)):
        classes.add(min(perm[i:] + perm[:i] for i in range(k)))
    mirror_same = sum(1 for cl in classes if min(tuple(reversed(cl))[i:] + tuple(reversed(cl))[:i] for i in range(k)) == cl)
    distinct = len({tuple(m.flatten()) for m in mats.values()})
    say(f"  k = {k}: char. polynomial on the span: {dict(cps)}; order {order if order else 'infinite'}; largest eigenvalue modulus {rho:.10f};"
        f" {len(mats)} orders give {distinct} distinct steps;")
    say(f"         classes under source-to-sink moves (rotations of the word): {len(classes)}; classes equal to their own reverse: {mirror_same}")
    RES["d"][k] = dict(charpoly=list(cps), order=order, rho=rho, classes=len(classes), self_mirror=mirror_same)
    if k == 4:
        lam = sp.Poly(cp.as_expr(), X)
        say(f"         k = 4: {sp.factor(cp.as_expr())}; real roots {[sp.N(r, 12) for r in sp.real_roots(lam)]}")
        # reversal conjugate by a relabelling
        P = np.eye(4, dtype=np.int64)[[3, 2, 1, 0]]
        Mr = mats[(3, 2, 1, 0)]
        say(f"         the reversed order is the inverse: {bool((Mr @ M == np.eye(4, dtype=np.int64)).all())}; it is the first order carried by the relabelling 1234 -> 4321"
            f" (a symmetry of the tetrahedron, not one of its mirrors): {bool((P @ M @ P.T == Mr).all())}")
say("  Classical (stated from memory, not checked at source: no network in this run): for a forest all Coxeter elements are conjugate (Coxeter;")
say("  Bourbaki, Lie V.6.1; Steinberg 1959); in general two Coxeter elements are conjugate exactly when their acyclic orientations are joined by")
say("  source-to-sink moves (Shi 1997-2001 for some families; Eriksson and Eriksson 2009 in general; also Speyer 2009, Macauley and Mortveit 2008).")
say("  With it: k = 2: one class (order 3; the two orders are inverse and conjugate by a mirror); k = 3: two classes, mirror images of each other: a hand;")
say("  k = 4: six classes = the cyclic orders of four = three necklaces (which two of the four are 'opposite') times a hand.")
say("  All orders have the same characteristic polynomial (any relabelling of the k chi is a symmetry of the Gram).")
# E12 realisation of the four
I12 = np.eye(12, dtype=np.int64)
M12 = I12.copy()
for r in rs:
    M12 = refl(12, r) @ M12
say(f"  at E12 with (a_i, n_i): the product of the four reflections: char. polynomial {sp.factor(sp.Matrix(M12.tolist()).charpoly(X).as_expr())}")
# what does the growing direction look like: eigenvector for the largest real root
ev = np.linalg.eig(M12.astype(float))
imax = int(np.argmax(np.abs(ev[0])))
v = np.real(ev[1][:, imax]); v = v / np.max(np.abs(v))
nrm = float(v @ CN[12] @ v)
say(f"         growing eigenvalue {abs(ev[0][imax]):.10f}; its direction has norm {nrm:.2e} (null: a light-like direction of the span);")
# components of the growing direction on the four roots
coef = np.linalg.lstsq(np.array(rs, dtype=float).T, v, rcond=None)[0]
say(f"         on the four roots its coefficients are proportional to {np.round(coef / np.max(np.abs(coef)), 6).tolist()}")
# the triple on the stack: translation
say("  three (the affine triangle; third root c + m delta, i.e. the pixel part -m n_1): the square of s_a s_b s_c:")
for m in (1, 2, -1):
    r3 = [vec(12, a, (0, 0, 0, 0)), vec(12, b, (0, 0, 0, 0)), vec(12, c, (-m, 0, 0, 0))]
    assert all(ip(12, r, r) == 2 for r in r3)
    Gm = refl(12, r3[0]) @ refl(12, r3[1]) @ refl(12, r3[2])
    G2 = Gm @ Gm
    dl = np.array(spacetime.delta(12), dtype=np.int64)
    okk = True
    for r in ROOTS:
        v0 = vec(12, r, (0, 0, 0, 0))
        want = v0 + m * e8.inner(r, tuple(int(x) for x in (a - c))) * dl
        okk &= bool((G2 @ v0 == want).all())
    say(f"      m = {m:+d}: (s_a s_b s_c)^2 (v, level) = (v, level + m <v, a - c>) on all 240 roots: {okk}  (a translation by m (a - c): the difference of the outer two mirrors)")
RES["d_triple_translation"] = "G^2 v = v + m <v, a - c> delta"

# ---------------------------------------------------------------------------------------------------------
say("\n" + "=" * 110)
say("ADDENDUM to item 2: which classes the ten-mirror steps W s_b are")
say("=" * 110)
MARK = {0: 1, 1: 2, 2: 3, 3: 4, 4: 6, 5: 5, 6: 4, 7: 3, 8: 2}
order = tick.STANDARD_ORDER
NAME = {0: "E8", 1: "D8", 2: "A8", 3: "A7 + A1", 4: "A5 + A2 + A1", 5: "A4 + A4", 6: "D5 + A3", 7: "E6 + A2", 8: "E7 + A1"}
dele = {}
for kdel in range(9):
    M = I8.copy()
    for q in order:
        if q != kdel:
            M = e8.S[q] @ M
    ct = tuple(sorted(Counter(len(o) for o in e8.orbits(M)).items()))
    dele[kdel] = (e8.matrix_order(M), cyc_string(M), ct)
fam = defaultdict(set)
for bi, bb in enumerate(ROOTS):
    Wb = W @ e8.reflection(bb)
    ct = tuple(sorted(Counter(len(o) for o in e8.orbits(Wb)).items()))
    fam[abs(FSUM[bb])].add((e8.matrix_order(Wb), cyc_string(Wb), ct))
say("  the nine with ONE NODE LEFT OUT (the Coxeter element of what is left of E9's diagram), against W s_b for b with |f(b)| = that node's mark:")
allok = True
for kdel in range(9):
    hit = dele[kdel] in fam[MARK[kdel]]
    allok &= hit
    say(f"     node {kdel} left out (mark {MARK[kdel]}; {NAME[kdel]}): order {dele[kdel][0]}, cyclotomics {dele[kdel][1]}; same order, char. polynomial and rings on the roots as some W s_b with |f(b)| = {MARK[kdel]}: {hit}")
for f in sorted(fam):
    if f:
        cover = {v for kd, v in dele.items() if MARK[kd] == f}
        say(f"     |f| = {f}: classes of W s_b: {len(fam[f])}; all of them among the node-left-out classes of that mark: {fam[f] <= cover}; orders {sorted(v[0] for v in fam[f])}")
# f = 0: two nodes left out: the hub and one more
two = {}
for k2 in (0, 1, 2, 3, 5, 6, 7, 8):
    M = I8.copy()
    for q in order:
        if q not in (4, k2):
            M = e8.S[q] @ M
    ct = tuple(sorted(Counter(len(o) for o in e8.orbits(M)).items()))
    two[k2] = (e8.matrix_order(M), cyc_string(M), ct)
say(f"     f = 0: classes of W s_b: {sorted((v[0], v[1]) for v in fam[0])}")
say(f"            the hub and one more node left out: {sorted(set((v[0], v[1]) for v in two.values()))}; every f = 0 class among them: {fam[0] <= set(two.values())}")
RES["addendum"] = dict(all_marks_hit=allok, f0_in_two=fam[0] <= set(two.values()))
json.dump(RES, open(os.path.join(HERE, "results7.json"), "w"), indent=1, default=str)
say("\nwritten: out7.txt, results7.json")
OUT.close()
