"""Run 2215: Z1 of the Born derivation (outcome labels carry their chances) as a symmetry the tower does itself.

Exact: sympy, fractions, integer matrices from physics/. One round. See predictions.md (written first).

A  the chronon: which turns of SU(2) permute the outcome split {z1, z2}; the half turn m (CRY-2007)
B  m inside E8: left turns by Hurwitz units on one quaternion half of an even (D8) frame; which are in W(E8)
C  dyadic fine-graining: k singlets, the half turns on the k chronons, transitivity; transpositions with B_k
D  the tick's own relabellings: centraliser C(W) and normaliser N(<W>) in W(E8); their action on the two fives
E  places: the largest set of roots pairwise +1; S_M on M places; divisibility of orbit sizes
F  counting: a relabelled count is the same count; the tick's tape under C(W), N(<W>), and under elements outside
"""
from __future__ import annotations

import itertools
import sys
from collections import Counter
from fractions import Fraction as F
from math import gcd
from pathlib import Path

import numpy as np
import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from physics.e8 import ROOTS, CARTAN, I8, THETA, S as REFL, reflection  # noqa: E402
from physics.tick import tick_matrix, DAY  # noqa: E402
from physics.labels import CS5, CSB5  # noqa: E402

out = []


def say(*a):
    s = " ".join(str(x) for x in a)
    print(s, flush=True)
    out.append(s)


C = sp.Matrix(CARTAN.tolist())
ROOTSET = set(ROOTS)
RA = np.array(ROOTS, dtype=np.int64)


def preserves_roots_int(M):
    """M integer numpy 8x8 acting on simple-root columns."""
    img = (M @ RA.T).T
    return all(tuple(int(x) for x in v) in ROOTSET for v in img)


def sym_to_np(M):
    assert all(x.is_integer for x in M), "not integral"
    return np.array([[int(x) for x in M.row(i)] for i in range(8)], dtype=np.int64)


# ------------------------------------------------------------------ A
say("== A. The chronon: turns that permute the outcome split ==")
a1, a2, b1, b2, x1, y1, x2, y2 = sp.symbols("a1 a2 b1 b2 x1 y1 x2 y2", real=True)
a, b = a1 + sp.I * a2, b1 + sp.I * b2
U = sp.Matrix([[a, -sp.conjugate(b)], [b, sp.conjugate(a)]])
z = sp.Matrix([x1 + sp.I * y1, x2 + sp.I * y2])
Uz = U * z
w1 = sp.expand(Uz[0] * sp.conjugate(Uz[0]))
alpha = x1**2 + y1**2
omega = x2**2 + y2**2
unit = {b2: sp.sqrt(1 - a1**2 - a2**2 - b1**2)}  # not used for solving; we solve coefficient equations directly
for name, target in (("keep: |(Uz)_1|^2 = alpha", alpha), ("swap: |(Uz)_1|^2 = omega", omega)):
    diff = sp.Poly(sp.expand(w1 - target), x1, y1, x2, y2)
    eqs = [sp.expand(c) for c in diff.coeffs()]
    eqs.append(a1**2 + a2**2 + b1**2 + b2**2 - 1)
    sol = sp.solve(eqs, [a1, a2, b1, b2], dict=True)
    say(f"  {name}: identically in z iff", sol)
m = sp.Matrix([[0, -1], [1, 0]])
say("  m = [[0,-1],[1,0]]: det", m.det(), "; m^2 =", (m * m).tolist(), "; m|0> =", list(m * sp.Matrix([1, 0])),
    "; m|1> =", list(m * sp.Matrix([0, 1])))
mz = m * z
say("  |(m z)_1|^2 - omega =", sp.simplify(sp.expand(mz[0] * sp.conjugate(mz[0])) - omega),
    "; |(m z)_2|^2 - alpha =", sp.simplify(sp.expand(mz[1] * sp.conjugate(mz[1])) - alpha))
say("  So the label-permuting turns are N(T) = T u mT (b = 0 keeps, a = 0 swaps); induced group S_2, all of it.")

# quaternion form: chi = z1 + z2 j = a + b i + c j + d k, alpha = a^2 + b^2
qa, qb, qc, qd = sp.symbols("qa qb qc qd", real=True)


def qmul(p, q):
    p0, p1, p2, p3 = p
    r0, r1, r2, r3 = q
    return (p0 * r0 - p1 * r1 - p2 * r2 - p3 * r3,
            p0 * r1 + p1 * r0 + p2 * r3 - p3 * r2,
            p0 * r2 - p1 * r3 + p2 * r0 + p3 * r1,
            p0 * r3 + p1 * r2 - p2 * r1 + p3 * r0)


chi = (qa, qb, qc, qd)
for nm, u in (("i", (0, 1, 0, 0)), ("j", (0, 0, 1, 0)), ("k", (0, 0, 0, 1))):
    r = [sp.expand(x) for x in qmul(u, chi)]
    say(f"  left turn by {nm}: chi -> {r}; alpha' = {sp.expand(r[0]**2 + r[1]**2)}")

# ------------------------------------------------------------------ B
say("\n== B. m inside E8: left turns on one quaternion half of an even frame ==")
# D8 inside E8: extended diagram minus node 1: chain -theta, a8, a7, a6, a5, a4, fork a3, a2.
alph = [sp.Matrix(I8[k].tolist()) for k in range(8)]          # alph[k] = simple root of node k+1
th = sp.Matrix(list(THETA))
e = [None] * 8
e[6] = (alph[2] + alph[1]) / 2   # e7 = (a3 + a2)/2
e[7] = (alph[1] - alph[2]) / 2   # e8 = (a2 - a3)/2
e[5] = e[6] + alph[3]            # e6 = e7 + a4
e[4] = e[5] + alph[4]            # e5 = e6 + a5
e[3] = e[4] + alph[5]            # e4 = e5 + a6
e[2] = e[3] + alph[6]            # e3 = e4 + a7
e[1] = e[2] + alph[7]            # e2 = e3 + a8
e[0] = e[1] - th                 # e1 = e2 - theta
G = sp.Matrix(8, 8, lambda i, j: (e[i].T * C * e[j])[0])
say("  Gram of the frame e1..e8 = identity:", G == sp.eye(8))
Emat = sp.Matrix.hstack(*e)                 # columns e_i in root coordinates
# coordinates x_i = <r, e_i> = r^T C e_i ; so x = (C Emat)^T r
P = (C * Emat).T                            # x = P r
Pinv = P.inv()
coords = [tuple(P * sp.Matrix(r)) for r in ROOTS]
nint = sum(1 for v in coords if all(x.is_integer for x in v))
nhalf = sum(1 for v in coords if all((2 * x).is_integer and not x.is_integer for x in v))
say(f"  roots in the frame: {nint} integer (+-e_i +- e_j), {nhalf} half-integer; total {len(coords)}")

hurwitz = []
for s in itertools.product((1, -1), repeat=1):
    pass
for idx in range(4):
    for sg in (1, -1):
        u = [0, 0, 0, 0]
        u[idx] = sg
        hurwitz.append(tuple(sp.Integer(x) for x in u))
for sgn in itertools.product((1, -1), repeat=4):
    hurwitz.append(tuple(sp.Rational(s, 2) for s in sgn))
say("  Hurwitz units:", len(hurwitz))


def left_mat(u):
    cols = []
    for basis in ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)):
        cols.append(sp.Matrix(qmul(u, basis)))
    return sp.Matrix.hstack(*cols)


W = tick_matrix()
Wsp = sp.Matrix(W.tolist())
Wpows = [np.linalg.matrix_power(W, t) for t in range(DAY)]
in_E8 = []
for u in hurwitz:
    L = sp.eye(8)
    L[0:4, 0:4] = left_mat(u)
    M = Pinv * L * P                       # acts on root coordinates
    ok = all(x.is_integer for x in M)
    if ok:
        Mn = sym_to_np(M)
        ok = preserves_roots_int(Mn)
    if ok:
        Ln = left_mat(u)
        r = [sp.expand(x) for x in Ln * sp.Matrix(chi)]
        alpha_new = sp.expand(r[0] ** 2 + r[1] ** 2)
        kind = "keeps alpha" if alpha_new == sp.expand(qa**2 + qb**2) else (
            "swaps alpha<->omega" if alpha_new == sp.expand(qc**2 + qd**2) else "mixes")
        comm = (Mn @ W == W @ Mn).all()
        # normalises <W>?  M W M^-1 = W^k for some k
        Minv = np.round(np.linalg.inv(Mn)).astype(np.int64)
        conj = Mn @ W @ Minv
        ks = [t for t in range(DAY) if (conj == Wpows[t]).all()]
        in_E8.append((u, kind, comm, ks))
say(f"  left turns on the first half that are in W(E8): {len(in_E8)} of 24")
for u, kind, comm, ks in in_E8:
    say(f"    u = {tuple(str(x) for x in u)}: {kind}; commutes with tick: {comm}; normalises <W>: {ks or 'no'}")
# m = left j on first half, as an element of W(E8)
Lj = sp.eye(8)
Lj[0:4, 0:4] = left_mat((0, 0, 1, 0))
M_m = sym_to_np(Pinv * Lj * P)
say("  m (left j on half 1) as an 8x8 integer matrix in root coordinates; order",
    next(n for n in range(1, 10) if (np.linalg.matrix_power(M_m, n) == I8).all()),
    "; det", int(round(np.linalg.det(M_m))))
# also both halves at once (u on each half)
both = 0
for u in hurwitz:
    L = sp.zeros(8)
    L[0:4, 0:4] = left_mat(u)
    L[4:8, 4:8] = left_mat(u)
    M = Pinv * L * P
    if all(x.is_integer for x in M) and preserves_roots_int(sym_to_np(M)):
        both += 1
say(f"  (aside) the same unit on both halves at once: {both} of 24 are in W(E8) in this frame")

# ------------------------------------------------------------------ C
say("\n== C. Dyadic fine-graining: k singlets, half turns on the chronons ==")
mI = np.array([[0, -1], [1, 0]], dtype=np.int64)
S2 = np.array([0, 1, -1, 0], dtype=np.int64)   # sqrt2 * singlet, basis |CE> = 00, 01, 10, 11


def kron_all(ms):
    out_ = np.array([[1]], dtype=np.int64)
    for x in ms:
        out_ = np.kron(out_, x)
    return out_


for k in range(1, 5):
    # state ordering (C1 E1)(C2 E2)...; pairs as tensor factors
    state = kron_all([S2.reshape(4, 1)] * k).ravel()
    allok = True
    perm_ok = True
    for s in itertools.product((0, 1), repeat=k):
        ops = []
        for si in s:
            mm = mI if si else np.eye(2, dtype=np.int64)
            ops.append(np.kron(mm, mm))           # m^s on C_i and on E_i
        V = kron_all(ops)
        if not (V @ state == state).all():
            allok = False
        # action on the C register labels: m^s alone on C, as a permutation with signs
        opsC = [mI if si else np.eye(2, dtype=np.int64) for si in s]
        VC = kron_all(opsC)
        for j in range(2 ** k):
            col = VC[:, j]
            nz = np.nonzero(col)[0]
            jj = int("".join(str(x) for x in s), 2)
            if len(nz) != 1 or nz[0] != (j ^ jj) or abs(col[nz[0]]) != 1:
                perm_ok = False
    say(f"  k = {k}: (m^s x m^s) S^(x)k = S^(x)k for all {2**k} s: {allok}; m^s sends label j to +-(j xor s): {perm_ok}")

# transpositions among (Z2)^k and among B_k = Z2 wr S_k acting on {0,1}^k


def bk_group(k):
    pts = list(itertools.product((0, 1), repeat=k))
    idx = {p: i for i, p in enumerate(pts)}
    elems = set()
    for flips in itertools.product((0, 1), repeat=k):
        for perm in itertools.permutations(range(k)):
            img = tuple(idx[tuple(p[perm[i]] ^ flips[i] for i in range(k))] for p in pts)
            elems.add(img)
    return elems


for k in range(1, 5):
    n = 2 ** k
    Bk = bk_group(k)
    flips_only = set()
    pts = list(itertools.product((0, 1), repeat=k))
    idx = {p: i for i, p in enumerate(pts)}
    for flips in itertools.product((0, 1), repeat=k):
        flips_only.add(tuple(idx[tuple(p[i] ^ flips[i] for i in range(k))] for p in pts))

    def ntrans(Gset):
        return sum(1 for g in Gset if sum(1 for i in range(n) if g[i] != i) == 2)

    def transitive(Gset):
        return len({g[0] for g in Gset}) == n
    say(f"  k = {k}, M = {n}: (Z2)^k order {len(flips_only)}, transitive {transitive(flips_only)}, transpositions "
        f"{ntrans(flips_only)}; B_k order {len(Bk)}, transpositions {ntrans(Bk)}; S_M would have {n*(n-1)//2}")

# ------------------------------------------------------------------ D
say("\n== D. The tick's own relabellings: C(W) and N(<W>) in W(E8) ==")
charpoly = sp.factor(Wsp.charpoly(sp.Symbol("x")).as_expr())
say("  charpoly of W:", charpoly)
# cyclic root: W^t r, t < 8, independent
cyc = None
for r in ROOTS:
    B = sp.Matrix.hstack(*[sp.Matrix((np.linalg.matrix_power(W, t) @ np.array(r)).tolist()) for t in range(8)])
    if B.det() != 0:
        cyc = r
        Bmat = B
        break
say("  a cyclic root:", cyc)
Binv = Bmat.inv()
units = [k for k in range(1, DAY) if gcd(k, DAY) == 1]
Nelems = {}   # key: bytes -> (matrix, k)
for kk in units:
    for rp in ROOTS:
        cols = [sp.Matrix((Wpows[(kk * t) % DAY] @ np.array(rp)).tolist()) for t in range(8)]
        Gk = sp.Matrix.hstack(*cols) * Binv
        if not all(x.is_integer for x in Gk):
            continue
        Gn = sym_to_np(Gk)
        if not (Gn @ W == Wpows[kk] @ Gn).all():
            continue
        if not preserves_roots_int(Gn):
            continue
        Nelems[Gn.tobytes()] = (Gn, kk)
Cel = [g for g, kk in Nelems.values() if kk == 1]
say(f"  |C(W)| = {len(Cel)};  |N(<W>)| = {len(Nelems)};  by k: {dict(sorted(Counter(kk for _, kk in Nelems.values()).items()))}")
negI = -I8
say("  -1 in C(W):", any((g == negI).all() for g in Cel), "; C(W) = +-W^t:",
    all(any((g == s * Wpows[t]).all() for t in range(DAY) for s in (1, -1)) for g in Cel))
W15 = Wpows[15]
rk = np.linalg.matrix_rank(W15 - I8)
gam = [r for r in ROOTS if (W15 @ np.array(r) == -np.array(r)).all()]
say(f"  W^15: rank(W^15 - 1) = {rk}, det {int(round(np.linalg.det(W15)))}; roots sent to their opposite: {gam}")
say("  W^15 = reflection in that root:", (W15 == reflection(gam[0])).all() if gam else None)

# action on the two fives: g c_i = eps c_pi(i)
CS = [np.array(c) for c in CS5]
CB = [np.array(c) for c in CSB5]


def gram5(cs):
    return [[int(np.array(x) @ CARTAN @ np.array(y)) for y in cs] for x in cs]


say("  Gram of the still five (CS5):", gram5(CS5))
say("  Gram of the turning five (CSB5):", gram5(CSB5))


def act_on_five(g, cs):
    perm, eps = [], set()
    for c in cs:
        img = g @ c
        hit = None
        for j, d in enumerate(cs):
            if (img == d).all():
                hit, s = j, 1
            elif (img == -d).all():
                hit, s = j, -1
        if hit is None:
            return None
        perm.append(hit)
        eps.add(s)
    return tuple(perm), tuple(sorted(eps))


acts = Counter()
act_still, act_turn = set(), set()
for g, kk in Nelems.values():
    s1 = act_on_five(g, CS)
    s2 = act_on_five(g, CB)
    acts[(s1 is not None, s2 is not None)] += 1
    if s1:
        act_still.add(s1)
    if s2:
        act_turn.add(s2)
say("  elements acting as +- permutations on (still five, turning five):", dict(acts))


def perm_group_info(ps):
    ps = {p for p, _ in ps}
    n = len(next(iter(ps)))
    trans = sum(1 for p in ps if sum(1 for i in range(n) if p[i] != i) == 2)
    cyc_types = Counter(tuple(sorted(len(cy) for cy in cycles(p))) for p in ps)
    return len(ps), trans, dict(cyc_types)


def cycles(p):
    seen, cs = set(), []
    for i in range(len(p)):
        if i in seen:
            continue
        c, j = [], i
        while j not in seen:
            seen.add(j)
            c.append(j)
            j = p[j]
        cs.append(c)
    return cs


say("  induced permutations of the still five (order, transpositions, cycle types):", perm_group_info(act_still))
say("  induced permutations of the turning five:", perm_group_info(act_turn))
Cstill = {act_on_five(g, CS)[0] for g in Cel}
Cturn = {act_on_five(g, CB)[0] for g in Cel}
say("  C(W) alone: still five", perm_group_info({(p, ()) for p in Cstill}), "; turning five",
    perm_group_info({(p, ()) for p in Cturn}))
say("  the tick's clocks on the fives: W^15 ->", act_on_five(W15, CS), act_on_five(W15, CB),
    "; W^10 ->", act_on_five(Wpows[10], CS), act_on_five(Wpows[10], CB),
    "; W^6 ->", act_on_five(Wpows[6], CS), act_on_five(Wpows[6], CB))


def orbit_sizes(gens_list):
    seen, sizes = set(), []
    for r in ROOTS:
        if r in seen:
            continue
        orb = {tuple(int(x) for x in g @ np.array(r)) for g in gens_list}
        seen |= orb
        sizes.append(len(orb))
    return Counter(sizes)


say("  orbit sizes on the 240 roots: <W>:", dict(sorted(orbit_sizes(Wpows).items())),
    "; C(W):", dict(sorted(orbit_sizes(Cel).items())),
    "; N(<W>):", dict(sorted(orbit_sizes([g for g, _ in Nelems.values()]).items())))
# order-4 elements: complex structures? and the joint action of colour transpositions
sq_neg = [g for g, _ in Nelems.values() if (g @ g == -I8).all()]
say(f"  elements of N(<W>) with g^2 = -1 (a complex structure, a 'half turn' of the whole eight): {len(sq_neg)}")
joint = Counter()
for g, kk in Nelems.values():
    p1, e1 = act_on_five(g, CS)
    p2, e2 = act_on_five(g, CB)
    if sum(1 for i in range(5) if p1[i] != i) == 2:
        joint[(p1, tuple(sorted(len(c) for c in cycles(p2))), e1, kk)] += 1
say("  elements inducing a transposition on the still five -> (still perm, turning-five cycle type, sign, k): count")
for key, v in sorted(joint.items()):
    say("     ", key, v)
cyc_sizes_N, cyc_sizes_C = set(), set()
for g, kk in Nelems.values():
    pw = [I8]
    while True:
        nx = g @ pw[-1]
        if (nx == I8).all():
            break
        pw.append(nx)
    szs = set(orbit_sizes(pw).keys())
    cyc_sizes_N |= szs
    if kk == 1:
        cyc_sizes_C |= szs
say("  orbit sizes on roots of cyclic subgroups <g>: g in C(W):", sorted(cyc_sizes_C), "; g in N(<W>):", sorted(cyc_sizes_N))
orders = Counter()
for g, _ in Nelems.values():
    X, n = g.copy(), 1
    while not (X == I8).all():
        X = g @ X
        n += 1
    orders[n] += 1
say("  element orders in N(<W>):", dict(sorted(orders.items())))

# ------------------------------------------------------------------ E
say("\n== E. Places: roots pairwise +1, S_M on M places ==")
r0 = ROOTS[0]
nb = [r for r in ROOTS if int(np.array(r) @ CARTAN @ np.array(r0)) == 1]
ip = {(x, y): int(np.array(x) @ CARTAN @ np.array(y)) for x in nb for y in nb}
best = []


def extend(clique, cand):
    global best
    if len(clique) > len(best):
        best = list(clique)
    for i, c in enumerate(cand):
        if len(clique) + len(cand) - i <= len(best):
            return
        extend(clique + [c], [d for d in cand[i + 1:] if ip[(c, d)] == 1])


extend([], nb)
places = [r0] + best
say(f"  root r0 has {len(nb)} roots at +1; largest set of roots pairwise +1 through r0: {len(places)}")
GP = sp.Matrix([[int(np.array(x) @ CARTAN @ np.array(y)) for y in places] for x in places])
say("  its Gram = I + J:", GP == sp.eye(len(places)) + sp.ones(len(places)), "; det(I + J) for 9 points would be",
    (sp.eye(9) + sp.ones(9)).det(), "!= 0, rank 9 > 8: no nine places (by hand)")
ok_tr = True
for i, j in itertools.combinations(range(len(places)), 2):
    mv = tuple(int(x) for x in np.array(places[i]) - np.array(places[j]))
    assert mv in ROOTSET
    R = reflection(mv)
    img = [tuple(int(x) for x in R @ np.array(p)) for p in places]
    want = list(places)
    want[i], want[j] = places[j], places[i]
    if img != want:
        ok_tr = False
say(f"  every mover mirror exchanges its two places and fixes the other six: {ok_tr} -> S_8 on the eight places")
mv01 = tuple(int(x) for x in np.array(places[0]) - np.array(places[1]))
Rm = reflection(mv01)
inN = any((Rm == g).all() for g, _ in Nelems.values())
say("  that mover mirror is in N(<W>):", inN)
say("  |W(E8)| = 696729600 =", sp.factorint(696729600), ": an orbit size of any subgroup divides it, so no "
    "transitive relabelling of M labels with a prime factor >= 11 in one E8 register (by hand)")
# CRY-1733's S5 on the turning five's movers: mirrors of c_i - c_j
say("  (CS5, CSB5 are 5 c_i: Gram 20 on the diagonal, -5 off; the movers are (c_i - c_j) = (CS_i - CS_j)/5)")
mov = []
for i, j in itertools.combinations(range(5), 2):
    dd = CB[i] - CB[j]
    assert (dd % 5 == 0).all()
    d = tuple(int(x) for x in dd // 5)
    mov.append((i, j, d in ROOTSET, d))
say("  the turning five's differences /5 are roots:", all(x[2] for x in mov))
R12 = reflection(mov[0][3])
say("  mover mirror (c'_0 - c'_1) on the turning five:", act_on_five(R12, CB), "; in N(<W>):",
    any((R12 == g).all() for g, _ in Nelems.values()))

# ------------------------------------------------------------------ F
say("\n== F. Counting: a relabelled count is the same count ==")


def share(tape, E):
    return F(sum(1 for l in tape if l in E), len(tape))


Om = (0, 1, 2)
bad = n = 0
for L in range(1, 7):
    for tape in itertools.product(Om, repeat=L):
        for pi in itertools.permutations(Om):
            t2 = [pi[l] for l in tape]
            for kk in Om:
                n += 1
                if share(t2, {pi[kk]}) != share(tape, {kk}):
                    bad += 1
say(f"  share(pi o tape, {{pi k}}) = share(tape, {{k}}): {n} checks, {bad} failures (tapes up to 6, all 6 pi)")

# the tick's tape <W^t a, b> for all 57,600 pairs
CR = RA @ CARTAN                       # rows r^T C


def tapes(gmat):
    A = (gmat @ RA.T)                  # columns g a
    T = np.empty((DAY, 240, 240), dtype=np.int8)
    for t in range(DAY):
        T[t] = ((Wpows[t] @ A).T @ CARTAN @ A).astype(np.int8)   # <W^t g a, g b>, a row, b column
    return T


T0 = tapes(I8)


def hist(T):
    return np.stack([(T == v).sum(axis=0) for v in (-2, -1, 0, 1, 2)])


H0 = hist(T0)


def compare(gmat, label):
    T = tapes(gmat)
    same_tape = int((T == T0).all(axis=0).sum())
    same_day = int((hist(T) == H0).all(axis=0).sum())
    say(f"  {label}: pairs with the same tape tick by tick {same_tape}/57600; same day's shares {same_day}/57600")
    return same_tape, same_day


compare(-I8, "g = -1 (each root to its opposite)")
compare(W15, "g = W^15 (the clock of two)")
compare(Wpows[10], "g = W^10 (the clock of three)")
compare(Wpows[6], "g = W^6 (the clock of five)")
nonC = [(g, kk) for g, kk in Nelems.values() if kk != 1]
gN, kN = nonC[0]
compare(gN, f"g in N(<W>), g W g^-1 = W^{kN}")
# the N tape is the same tape read in another order: T_g[t] = T0[k' t], g^-1 W g = W^k'
ok_perm = True
for g, kk in Nelems.values():
    Tg = tapes(g)
    kp = pow(kk, -1, DAY)   # g W g^-1 = W^kk  =>  g^-1 W g = W^(kk^-1)
    for t in range(DAY):
        if not (Tg[t] == T0[(kp * t) % DAY]).all():
            ok_perm = False
            break
    if not ok_perm:
        break
say("  for all 480 g in N(<W>): tape of (ga, gb) at tick t = tape of (a, b) at tick k't, all pairs:", ok_perm)
allN_day = all(compare(g, f"   N element k={kk}")[1] == 57600 for g, kk in list(Nelems.values())[::max(1, len(Nelems) // 6)])
compare(REFL[1], "g = s_1 (the first storey's mirror)")
compare(M_m, "g = m (left j on one quaternion half)")
compare(Rm, "g = a mover mirror of two places")
compare(R12, "g = a mover mirror of the turning five (CRY-1733's S5)")

Path(__file__).with_name("out.txt").write_text("\n".join(out) + "\n")

# ------------------------------------------------------------------ G (added after the first pass, same round)
say("\n== G. Additions: P3's event and m; empty against full ticks; orbits of 2-generated subgroups of N(<W>) ==")
H2 = sp.Matrix([[1, 1], [1, -1]]) / sp.sqrt(2)
Ev = sp.kronecker_product(H2, sp.eye(2))          # P3's event on two lines, chronon C^2 inside each line
mm = sp.kronecker_product(sp.eye(2), m)            # the same half turn m on both lines' chronons
say("  P3's event commutes with m on the chronons:", sp.simplify(Ev * mm - mm * Ev) == sp.zeros(4))
m1 = sp.kronecker_product(sp.Matrix([[1, 0], [0, 0]]), m) + sp.kronecker_product(sp.Matrix([[0, 0], [0, 1]]), sp.eye(2))
say("  ... m on ONE line's chronon only: commutes with the event:", sp.simplify(Ev * m1 - m1 * Ev) == sp.zeros(4),
    "(so a local relabelling is undone by the partner, not by commuting with the event)")
ta, tb = sp.symbols("ta tb", real=True)
Dph = sp.diag(sp.exp(sp.I * ta), sp.exp(sp.I * tb))
say("  m diag(e^ia, e^ib) m^-1 =", sp.simplify(m * Dph * m.inv()).tolist(), ": m normalises the torus, swapping the phases")
# empty against full ticks: g_t(a) = <W^t a, theta>
thr = np.array(THETA) @ CARTAN
bits = np.stack([(Wpows[t] @ RA.T).T @ thr for t in range(DAY)])   # 30 x 240
empty = int((bits == 0).sum())
say(f"  over the 240 roots and 30 ticks: empty ticks {empty} of {240*DAY} = {F(empty, 240*DAY)}; "
    f"so no permutation of the roots sends every root's share of empty ticks alpha(a) to 1 - alpha(a) "
    f"(that needs the total to be {240*DAY//2})")
alph_r = {ROOTS[i]: F(int((bits[:, i] == 0).sum()), DAY) for i in range(240)}
cnt = Counter(alph_r.values())
say("  alpha(a) over roots:", {str(k): v for k, v in sorted(cnt.items())})
unmatched = sum(v for k, v in cnt.items() if cnt.get(1 - k, 0) != v)
say(f"  roots whose alpha has no partner class 1 - alpha of equal size: {unmatched}")
# 2-generated subgroups of N(<W>) on the roots, as permutations
rindex = {r: i for i, r in enumerate(ROOTS)}
Nperm = []
for g, _ in Nelems.values():
    img = (g @ RA.T).T
    Nperm.append(np.array([rindex[tuple(int(x) for x in v)] for v in img], dtype=np.int64))
cycsubs = {}
for p in Nperm:
    pw, x = [], np.arange(240)
    while True:
        x = p[x]
        pw.append(tuple(x))
        if (x == np.arange(240)).all():
            break
    cycsubs[frozenset(pw)] = p
reps = list(cycsubs.values())
say(f"  distinct cyclic subgroups of N(<W>): {len(reps)}")


def closure(gens):
    idt = tuple(range(240))
    elems = {idt}
    frontier = [np.arange(240)]
    while frontier:
        new = []
        for x in frontier:
            for gg in gens:
                y = gg[x]
                ty = tuple(y)
                if ty not in elems:
                    elems.add(ty)
                    new.append(y)
        frontier = new
    return elems


sizes2 = set()
for i in range(len(reps)):
    for j in range(i, len(reps)):
        H = closure([reps[i], reps[j]])
        Harr = np.array(list(H))
        seen = np.zeros(240, bool)
        for r in range(240):
            if not seen[r]:
                orb = set(Harr[:, r].tolist())
                for o in orb:
                    seen[o] = True
                sizes2.add(len(orb))
say("  orbit sizes on roots of all 2-generated subgroups of N(<W>):", sorted(sizes2))
divs = [d for d in sp.divisors(480) if d <= 60]
say("  divisors of 480 up to 60 (the largest N-orbit):", divs, "; not met as an orbit size:",
    [d for d in divs if d not in sizes2])

Path(__file__).with_name("out.txt").write_text("\n".join(out) + "\n")
