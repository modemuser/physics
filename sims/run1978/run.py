"""Run 1978: the angle between the day vector and the turn of four. Exact. src/python/physics/ read-only."""
import sys; sys.dont_write_bytecode = True
import json, itertools, random
import numpy as np
from fractions import Fraction as Fr
from collections import Counter, defaultdict
import physics.tick as Tk, physics.labels as Lb
from physics.e8 import ROOTS, inner, CARTAN, S, THETA, I8
R = np.array(list(ROOTS), dtype=np.int64); NR = len(R); RIDX = {tuple(r): i for i, r in enumerate(R.tolist())}
Cm = CARTAN.astype(np.int64)
b = np.array(Tk.day_vector(), dtype=np.int64); C4 = Tk.turn_of_four().astype(np.int64)
W = Tk.tick_matrix().astype(np.int64)
inv = lambda M: np.rint(np.linalg.inv(M)).astype(np.int64)
def order(M, cap=200):
    X = M.copy()
    for n in range(1, cap + 1):
        if (X == I8).all(): return n
        X = M @ X
    return None
RC = R @ Cm  # row r -> C r ; <a, v> = RC @ v
def pw(M, k): return np.linalg.matrix_power(M, k)
def fr(x): return str(Fr(int(x.numerator) if hasattr(x,'numerator') else x))
def vecfr(v4, d): return [str(Fr(int(x), d)) for x in v4]
P = lambda *a: print(*a, flush=True)

def split(C, bv):
    """m = (1/4) sum C^-i bv (C-fixed part), y = bv - m. Returns 4m (int), 4y (int), |m|^2, |y|^2 (Fractions)."""
    Ci = inv(C); m4 = sum((pw(Ci, i) @ bv for i in range(4)), np.zeros(8, dtype=np.int64))
    y4 = 4 * bv - m4
    return m4, y4, Fr(inner(m4, m4), 16), Fr(inner(y4, y4), 16)
def frames(C, bv):
    Ci = None
    cols = [RC @ (pw(inv(C), i) @ bv) for i in range(4)]   # f(C^i a) = <a, C^-i bv>
    return np.stack(cols, axis=1)                             # 240 x 4
def kinds(F):
    T = F.sum(1); e2 = (T * T - (F * F).sum(1)) // 2; z = (F == 0).all(1)
    lad = (np.diff(np.sort(F, 1), axis=1) == 1).all(1)
    return dict(ladder=int(lad.sum()), time=int(((e2 > 0) & ~z).sum()), space=int(((e2 < 0) & ~z).sum()),
                null=int(((e2 == 0) & ~z).sum()), zero=int(z.sum()))
def stat(C, bv):
    m4, y4, m2, y2 = split(C, bv); F = frames(C, bv); k = kinds(F)
    return dict(m2=str(m2), y2=str(y2), fixes_b=bool((C @ bv == bv).all()), **k)

# ===== 1. =====
P("=== 1. b = m + y under C4 (older labels)  b =", tuple(b), " <b,b> =", inner(b, b))
m4, y4, m2, y2 = split(C4, b)
Cs = [[int(x) for x in row] for row in CARTAN]
# fractions in simple-root coordinates
P("4m =", tuple(m4), " m =", vecfr(m4, 4), " |m|^2 =", m2)
P("4y =", tuple(y4), " y =", vecfr(y4, 4), " |y|^2 =", y2, " <m,y> =", Fr(inner(m4, y4), 16))
F = frames(C4, b); T = F.sum(1)
assert all(T[i] == inner(R[i], m4) for i in range(NR)); P("T(a) = <a, 4m> on all 240 roots: True")
Ci = inv(C4); ys = [pw(Ci, i) @ y4 for i in range(4)]
s = np.stack([RC @ yv for yv in ys], axis=1)         # 4 * s_i(a) = <a, C^-i 4y>
assert (4 * F - T[:, None] == s).all(); P("s_i(a) = f(C^i a) - T/4 = <a, C^-i y> on all 240 roots: True")
P("Gram <y, C^-i y>, i=0..3:", [Fr(inner(y4, v), 16) for v in ys], " (sum over i = 0)")
s2 = [Fr(int((s[i] ** 2).sum()), 16) for i in range(NR)]
mat = Lb.matter_roots(); midx = {RIDX[tuple(r)] for r in mat}
P("|s|^2 on 128 matter roots:", Counter(s2[i] for i in midx))
P("|s|^2 on the other 112 roots (value: multiplicity):", sorted(Counter(s2[i] for i in range(NR) if i not in midx).items()))
fixed = [i for i in range(NR) if (F[i] == F[i][0]).all()]
P("roots with f(C^i a) all equal:", len(fixed), " (these are the roots C4 fixes?)", all((C4 @ R[i] == R[i]).all() for i in fixed))
Q = sum(np.outer(v, v) for v in ys)  # |s|^2(a) = sum_i <a,C^-i y>^2 = a^T Cm Q' Cm a /16 with Q' = sum y y^T
P("|s|^2 as form on all 240:", Counter(s2).most_common())
P("|s|^2 = sum_i <a, C^-i y>^2 = (1/16) a^T Cartan [sum_i (C^-i 4y)(C^-i 4y)^T] Cartan a; the matrix sum_i (4y_i)(4y_i)^T =\n", Q)

# ===== 2. =====
P("\n=== 2. turns of four")
# the six: W(A3) on nodes 7, 8, theta
gens = [S[7], S[8], S[0]]
grp = {I8.tobytes(): I8.copy()}; fr_ = [I8.copy()]
while fr_:
    new = []
    for g in fr_:
        for s_ in gens:
            h = s_ @ g
            if h.tobytes() not in grp: grp[h.tobytes()] = h; new.append(h)
    fr_ = new
P("group of nodes 7, 8, theta:", len(grp), " orders:", dict(Counter(order(g) for g in grp.values())))
six = [g for g in grp.values() if order(g) == 4]
gN = np.array(json.load(open('sims/run1937/results.json'))['gN_matrix'], dtype=np.int64); gNi = inv(gN)
rows = []
def addrow(name, C, bv):
    d = stat(C, bv); d['name'] = name; rows.append(d); return d
for j, g in enumerate(six):
    addrow(f"six[{j}]{' =C4' if (g==C4).all() else ' =C4^-1' if (g==inv(C4)).all() else ''}", g, b)
addrow("gN^-1 C4 gN (C4')", gNi @ C4 @ gN, b); addrow("gN C4 gN^-1", gN @ C4 @ gNi, b)
for k in (1, 2, 5, 10, 15):
    addrow(f"W^{k} C4 W^-{k}", pw(W, k) @ C4 @ pw(inv(W), k), b)
# 256 orders, induced turn with own day vector, and fixed C4 with own day vector
fix_c4 = Counter(); ind = Counter()
for od in Tk.all_orders():
    bo = np.array(Tk.day_vector(od), dtype=np.int64)
    Cind = I8.copy()
    for nd in od:
        if nd in (7, 8, 0): Cind = S[nd] @ Cind
    assert order(Cind) == 4
    d = stat(Cind, bo); ind[(d['m2'], d['y2'], d['fixes_b'], d['ladder'], d['time'], d['space'], d['null'], d['zero'])] += 1
    d = stat(C4, bo); fix_c4[(d['m2'], d['y2'], d['fixes_b'], d['ladder'], d['time'], d['space'], d['null'], d['zero'])] += 1
for r in rows: P("  ", r)
P("256 orders, induced turn with the order's own b: (m2,y2,fixes b,ladder,time,space,null,zero): count"); [P("  ", k, v) for k, v in sorted(ind.items())]
P("256 orders, fixed C4 with the order's own b:"); [P("  ", k, v) for k, v in sorted(fix_c4.items())]
grouped = Counter((r['m2'], r['y2']) for r in rows); P("grouped (m2, y2) among the named turns of the older b:", grouped)
# why the same: all six have the same fixed space
pa3 = [S[7], S[8], S[0]]
P("fixed space of each of the six = orthogonal complement of the A3 plane (the same for all six):",
  all(all((g @ x == x).all() for x in [r for r in R if all(inner(r, a) == 0 for a in (I8[6], I8[7], np.array(THETA)))]) for g in six))

# ===== 3. normaliser / centraliser of W =====
P("\n=== 3a. elements g of W(E8) with g W g^-1 = W^k")
cand_a = None
for r in R:
    B = np.stack([pw(W, j) @ r for j in range(8)], axis=1)
    if round(np.linalg.det(B)) != 0: cand_a = r; break
Bi = np.linalg.inv(B.astype(float)); P("cyclic vector a1 =", tuple(cand_a), "; det of its W-orbit matrix =", round(np.linalg.det(B)))
Wi = inv(W); results = {}
for k in [k for k in range(1, 30) if np.gcd(k, 30) == 1]:
    Wk = pw(W, k)
    found = []
    for r in R:
        Im = np.stack([pw(Wk, j) @ r for j in range(8)], axis=1)
        g = Im @ Bi; gi = np.rint(g).astype(np.int64)
        if np.abs(g - gi).max() > 1e-9: continue
        if not (gi.T @ Cm @ gi == Cm).all(): continue
        if not (gi @ W == Wk @ gi).all(): continue
        found.append(gi)
    results[k] = found
    P("  k =", k, ": number of g with g W = W^k g:", len(found), " orders:", dict(Counter(order(g) for g in found)))
allg = [g for v in results.values() for g in v]
P("normaliser-of-<W> part with g W g^-1 = W^k, k coprime to 30: total", len(allg), "; elements of order 4:", sum(order(g) == 4 for g in allg))
cent = results[1]; P("centraliser of W: size", len(cent), " contains -1:", any((g == -I8).all() for g in cent), " W^15 = -1:", (pw(W, 15) == -I8).all(), " element orders", dict(Counter(order(g) for g in cent)))
c4n = [g for g in allg if order(g) == 4]
for g in c4n:
    d = stat(g, b); P("   order-4 element of the normaliser:", d)

P("\n=== 3b. products of three reflections in a chain of three roots (A3), all orders of the factors, order 4 kept")
refl = lambda v: (I8 - np.outer(v, v @ Cm))
adj = {i: [j for j in range(NR) if inner(R[i], R[j]) == -1] for i in range(NR)}
seen = {}
for i in range(NR):
    for j in adj[i]:
        for k in adj[j]:
            if inner(R[i], R[k]) != 0: continue
            si, sj, sk = refl(R[i]), refl(R[j]), refl(R[k])
            for prod in (sk @ sj @ si, sk @ si @ sj, sj @ sk @ si, sj @ si @ sk, si @ sk @ sj, si @ sj @ sk):
                if prod.tobytes() not in seen and order(prod) == 4: seen[prod.tobytes()] = prod
chains = list(seen.values()); P("distinct elements of order 4 that are a product of three reflections of a chain A3:", len(chains))
M4 = lambda C: I8 + C + pw(C, 2) + pw(C, 3)
ydist = Counter(); ylad = defaultdict(Counter); ysp = defaultdict(Counter)
for C in chains:
    d = stat(C, b); ydist[d['y2']] += 1; ylad[d['y2']][d['ladder']] += 1; ysp[d['y2']][(d['time'], d['space'], d['null'], d['zero'])] += 1
P("|y|^2 over those elements (value: count):", sorted(ydist.items(), key=lambda t: Fr(t[0])))
for y_, c in sorted(ylad.items(), key=lambda t: Fr(t[0])): P("   y2 =", y_, " ladder counts:", dict(c), " (time,space,null,zero):", dict(ysp[y_]))

# ===== 4. whole orbit of b, all classes of order four =====
P("\n=== 4. the orbit of b under W(E8)")
def orbit(v0):
    seen_ = {v0.tobytes()}; front = np.array([v0], dtype=np.int16); allv = [front]
    while len(front):
        out = []
        for k in range(1, 9):
            p = front.astype(np.int32) @ Cm[:, k - 1]
            nv = front.copy(); nv[:, k - 1] -= p.astype(np.int16)
            out.append(nv)
        cat = np.unique(np.concatenate(out), axis=0)
        keep = np.array([row.tobytes() not in seen_ for row in cat]) if len(cat) < 50000 else None
        if keep is None:
            h = [row.tobytes() for row in cat]; keep = np.array([x not in seen_ for x in h])
        cat = cat[keep]
        for row in cat: seen_.add(row.tobytes())
        front = cat; allv.append(front)
    return np.concatenate([a for a in allv if len(a)])
ORB = orbit(b.astype(np.int16)).astype(np.int64)
P("orbit size", len(ORB), " (|W|/|W(A1 A2 A4)| = 696729600/1440 =", 696729600 // 1440, ")")
# classes of order 4: invariants
def cycles_on_roots(g):
    img = np.array([RIDX[tuple(x)] for x in (R @ g.T).tolist()]); seen_ = [False] * NR; cyc = Counter()
    for i in range(NR):
        if seen_[i]: continue
        n = 0; j = i
        while not seen_[j]: seen_[j] = True; j = img[j]; n += 1
        cyc[n] += 1
    return tuple(sorted(cyc.items()))
def charpoly(g): return tuple(int(round(x)) for x in np.poly(g.astype(float)))
reps = {}
def consider(g):
    if order(g) != 4: return
    key = (charpoly(g), cycles_on_roots(g))
    if key not in reps: reps[key] = g
rng = random.Random(1978); sim = [I8] + [S[i] for i in range(9)]
def rand_elem(L): 
    M = I8.copy()
    for _ in range(L): M = S[rng.randrange(1, 9)] @ M
    return M
for _ in range(4000):
    g = rand_elem(rng.randrange(8, 120)); o = order(g)
    if o and o % 4 == 0: consider(pw(g, o // 4))
rr = lambda: R[rng.randrange(NR)]
for _ in range(6000):
    k = rng.randrange(2, 9); M = I8.copy()
    for _ in range(k): M = refl(rr()) @ M
    o = order(M)
    if o and o % 4 == 0: consider(pw(M, o // 4))
for sub in itertools.product((0, 1), repeat=9):                      # parabolic subgroups of E9's diagram: products of subsets
    nodes = [i for i in range(9) if sub[i]]
    if not nodes: continue
    M = I8.copy()
    for nd in nodes: M = S[nd] @ M
    o = order(M)
    if o and o % 4 == 0: consider(pw(M, o // 4))
consider(C4)
P("classes of elements of order 4 found (charpoly + cycle type on the 240 roots):", len(reps))
Wroots = R
def class_stats(g, V, chunk=24000):
    """over the whole orbit V (rows): |y|^2 numerator over 16 and ladder/time/space/null/zero counts."""
    Cinv = [pw(inv(g), i) for i in range(4)]
    out = Counter()
    M4m = I8 + g + pw(g, 2) + pw(g, 3)
    for st in range(0, len(V), chunk):
        Vc = V[st:st + chunk]
        mv = Vc @ M4m.T                                       # 4 m for each v
        m16 = np.einsum('ij,jk,ik->i', mv, Cm, mv)
        y16 = 16 * 30 - m16                                   # 16 |y|^2
        Fs = np.stack([(Vc @ Cinv[i].T) @ Cm @ R.T for i in range(4)], axis=2)    # (n, 240, 4)
        T = Fs.sum(2); e2 = (T * T - (Fs * Fs).sum(2)) // 2; z = (Fs == 0).all(2)
        lad = (np.diff(np.sort(Fs, 2), axis=2) == 1).all(2)
        tl = ((e2 > 0) & ~z).sum(1); sp_ = ((e2 < 0) & ~z).sum(1); nl = ((e2 == 0) & ~z).sum(1); zr = z.sum(1); ld = lad.sum(1)
        fixb = (Vc @ g.T == Vc).all(1)
        for tup in zip(y16.tolist(), fixb.tolist(), ld.tolist(), tl.tolist(), sp_.tolist(), nl.tolist(), zr.tolist()): out[tup] += 1
    return out
classout = {}
for ci, (key, g) in enumerate(sorted(reps.items(), key=lambda kv: str(kv[0]))):
    cp = key[0]; ev = np.linalg.eigvals(g.astype(float))
    mult = lambda z: int(sum(abs(e - z) < 1e-6 for e in ev))
    dist = class_stats(g, ORB)
    ydist = Counter(); 
    for (y16, fx, ld, tl, sp_, nl, zr), c in dist.items(): ydist[Fr(y16, 16)] += c
    quals = (mult(1j) >= 1 and mult(-1) >= 1)
    P(f"\nclass {ci}: cycle type on roots {key[1]}, eigenvalue multiplicities (1, -1, i, -i) = ({mult(1)},{mult(-1)},{mult(1j)},{mult(-1j)}); has a rotation i, -1: {quals}")
    P("   |y|^2 over the orbit of b (value: number of orbit points, share):", sorted((str(k), v) for k, v in ydist.items()))
    # ladder-on-128 (>=128 ladders) and ladder counts by y2
    lad_by = defaultdict(Counter)
    for (y16, fx, ld, tl, sp_, nl, zr), c in dist.items(): lad_by[Fr(y16, 16)][ld] += c
    for k_, v_ in sorted(lad_by.items()): P("   y2 =", k_, " ladder counts (number of ladder roots: orbit points):", sorted(v_.items())[:12], "..." if len(v_) > 12 else "")
    classout[ci] = dict(cycle=str(key[1]), quals=quals, y2={str(k): v for k, v in ydist.items()},
                        ladder128={str(k): int(sum(c for l, c in v.items() if l >= 128)) for k, v in lad_by.items()})
    # joint with all of (y2, ladder, time, space, null, zero) for the rows with 128 ladders
    for (y16, fx, ld, tl, sp_, nl, zr), c in sorted(dist.items()):
        if ld >= 128: P("      row y2 =", Fr(y16, 16), "fixes b", fx, "ladder", ld, "time", tl, "space", sp_, "null", nl, "zero", zr, ": orbit points", c)
json.dump(classout, open('sims/run1978/results.json', 'w'), indent=1)

# ===== 5. the five chi and the places =====
P("\n=== 5. the five chi and the turn of four")
five_old = [I8[4]]
five_old = [np.array(x) for x in (I8[4], I8[4] + I8[5], I8[4] + I8[5] + I8[6], I8[4] + I8[5] + I8[6] + I8[7], I8[4] + I8[5] + I8[6] + I8[7] - np.array(THETA))]
nm = ['X', '1', '2', '3', '4']
P("older five (alpha_5, +alpha_6, +alpha_7, +alpha_8, - theta): Gram", [[inner(a, c) for c in five_old] for a in five_old])
P("C4 on the older five:", [(nm[i], bool((C4 @ x == x).all())) for i, x in enumerate(five_old)])
sum5 = sum(five_old); P("sum of the older five =", tuple(sum5), " -gN b =", tuple(-(gN @ b)), " b =", tuple(b))
P("<b, older chi_k> =", [inner(b, x) for x in five_old], " <gN b, older chi_k> =", [inner(gN @ b, x) for x in five_old])
# m = projection of b onto span(older five): solve Gram x = <b,.>
G5 = sp_G = __import__('sympy').Matrix([[inner(a, c) for c in five_old] for a in five_old]); import sympy as sp
rhs = sp.Matrix([inner(b, x) for x in five_old]); xs = G5.LUsolve(rhs)
P("coefficients x_k with m = sum x_k chi_k:", list(xs), " |m|^2 =", (xs.T * G5 * xs)[0], " m = 4m/4:", [str(Fr(int(v), 4)) for v in m4], " check:", [sum(xs[k] * int(five_old[k][i]) for k in range(5)) for i in range(8)])
P("so b = m + y, m in the span of the five (C4 fixes it), y orthogonal to all five")
A3 = [I8[6], I8[7], -np.array(THETA)]
P("A3 simple roots alpha_7, alpha_8, -theta: Gram", [[inner(a, c) for c in A3] for a in A3], " <b, simple root> =", [inner(b, a) for a in A3])
Ga = sp.Matrix([[inner(a, c) for c in A3] for a in A3]); fb = sp.Matrix([inner(b, a) for a in A3]); coef = Ga.inv() * fb
P("projection of b on the A3 plane = sum c_j alpha_j with c =", list(coef), " squared length f^T Cartan(A3)^-1 f =", (fb.T * Ga.inv() * fb)[0], " = |rho(A3)|^2 = 5 when f = -(1,1,1)")
yA3 = sum(coef[j] * sp.Matrix([int(x) for x in A3[j]]) for j in range(3)); P("y from the A3 plane =", [str(v) for v in yA3], " vs y =", [str(Fr(int(v), 4)) for v in y4])
# tick-space chi and the ring (places), C4 and C4'
chi = [inv(gN) @ x for x in five_old]; P("tick chi = gN^-1 older chi; sum =", tuple(sum(chi)), "= -b:", (sum(chi) == -b).all())
C4p = gNi @ C4 @ gN
for name, Cx in (("C4 (older turn, in the tick's coordinates)", C4), ("C4' = gN^-1 C4 gN", C4p), ("gN C4 gN^-1", gN @ C4 @ gNi)):
    ims = [Cx @ x for x in chi]; perm = [next((j for j, c in enumerate(chi) if (c == im).all()), None) for im in ims]
    cs = [np.array(c) for c in Lb.CS5]; cb = [np.array(c) for c in Lb.CSB5]
    permc = [next((j for j, c in enumerate(cs) if (c == Cx @ x).all()), None) for x in cs]; permb = [next((j for j, c in enumerate(cb) if (c == Cx @ x).all()), None) for x in cb]
    P("  ", name, ": the tick chi go to chi index", perm, "; CS5 ->", permc, "; the ring of five CSB5 ->", permb, "; fixes b:", (Cx @ b == b).all())
    P("      Gram <Cx chi_k, chi_l> =", [[inner(Cx @ x, c) for c in chi] for x in chi])
P("tick chi: <chi_k, chi_l> =", [[inner(a, c) for c in chi] for a in chi])
P("sin^2 = |y|^2/|b|^2 =", y2 / 30, " cos^2 =", m2 / 30)
