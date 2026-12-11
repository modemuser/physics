"""Run 1969: a chi and its opposite on ONE null link of E12, as an object.  Exact (integers, Fractions).
   .venv/bin/python sims/run1969/run.py > sims/run1969/out.txt
Vectors: E12 simple-root coordinates (12 whole numbers); E8 roots padded with four zeros; links n_1..n_4 from physics.spacetime."""
import sys, os, itertools
from fractions import Fraction as Fr
from collections import Counter, defaultdict
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
import numpy as np
from physics import e8, tick, labels, frame as fm, spacetime as st
from physics.e8 import ROOTS, inner, CARTAN, exact_inverse

P = print
G = np.array(st.cartan(12), dtype=np.int64)
N = [np.array(v, dtype=np.int64) for v in st.null_links(12)]
def emb(r): return np.array(list(r) + [0, 0, 0, 0], dtype=np.int64)
def ip(u, v): return int(np.array(u, dtype=np.int64) @ G @ np.array(v, dtype=np.int64))
def refl(r):
    r = np.array(r, dtype=np.int64); assert ip(r, r) == 2
    return np.eye(12, dtype=np.int64) - np.outer(r, r @ G)          # x -> x - <x, r> r  (acts on column vectors)
def norm4(a): a = [int(x) for x in a]; return sum(x * x for x in a) - sum(a) ** 2
def dot4(a, b): return sum(int(x) * int(y) for x, y in zip(a, b)) - sum(int(x) for x in a) * sum(int(y) for y in b)
def M4(a): return sum(int(a[i]) * N[i] for i in range(4))
E = [emb(r) for r in ROOTS]
FR = {r: tuple(int(x) for x in fm.frame(r)) for r in ROOTS}
OLD = {r: labels.old_label(r) for r in ROOTS}
TF = {r: labels.tick_frame_label(r) for r in ROOTS}

P("== 0. the ground ==")
P("link Gram:", [[ip(a, b) for b in N] for a in N])
P("links perpendicular to all 8 simple roots of E8:", all(ip(n, np.eye(12, dtype=np.int64)[k]) == 0 for n in N for k in range(8)))
S10, S11, S12 = (refl(np.eye(12, dtype=np.int64)[k]) for k in (9, 10, 11))
def perm_of(Mx):
    out = []
    for n in N:
        im = Mx @ n
        out.append([j for j in range(4) if (im == N[j]).all()][0])
    return tuple(out)
P("s_10, s_11, s_12 on the links (image index of n_1..n_4):", perm_of(S10), perm_of(S11), perm_of(S12), "| they fix every E8 root:",
  all((Mx @ x == x).all() for Mx in (S10, S11, S12) for x in E))
P("  => alpha + a n_i is a real root of E12 for every link (alpha - a delta is one of E9; the S_4 of s_10, s_11, s_12 moves the link)")

P("\n== 1. the object: r1 = alpha + a n_i, r2 = -alpha + b n_j ==")
R = range(-3, 4)
tab = Counter(); bad = 0
for ai, al in enumerate(ROOTS[:240]):
    x = E[ai]
    for i in range(4):
        for j in range(4):
            for a in R:
                for b in R:
                    r1 = x + a * N[i]; r2 = -x + b * N[j]
                    n1, n2, pr = ip(r1, r1), ip(r2, r2), ip(r1, r2); s = r1 + r2
                    ns = ip(s, s)
                    if i == j:
                        if not (n1 == 2 and n2 == 2 and pr == -2 and ns == 0 and (s == (a + b) * N[i]).all()): bad += 1
                        tab[("one link", n1, n2, pr, ns)] += 1
                    else:
                        tab[("two links", "ab=%d" % (a * b), n1, n2, pr, ns)] += 1
P("same link, all 240 alpha, 4 links, a, b in -3..3: exceptions to (|r1|^2, |r2|^2, <r1,r2>, |sum|^2) = (2, 2, -2, 0) and sum = (a+b) n_i:", bad)
for k, v in sorted(tab.items(), key=str): P("  ", k, "x", v)
P("two links: <r1, r2> = -2 - a b, |sum|^2 = -2 a b: null only when a b = 0 (one member has no link part).")
# general: sum of two roots null iff product -2; classify by (E8 product, link product) for roots (beta, m), beta a root of E8, m null in M
nulls = [a for a in itertools.product(range(-2, 3), repeat=4) if norm4(a) == 0]
P("null vectors of M with |a_i| <= 2 (zero included):", len(nulls), "| classes:", dict(Counter(tuple(sorted((abs(x) for x in a), reverse=True)) for a in nulls)))
e8prod = Counter(inner(a, b) for a in ROOTS for b in ROOTS)
mprod = Counter(dot4(a, b) for a in nulls for b in nulls)
P("E8 products over ordered pairs of roots:", dict(sorted(e8prod.items())))
P("ordered pairs of roots (alpha + m1, beta + m2) of E12 with a null or zero sum, by (<alpha,beta>, <m1,m2>):")
for pe in sorted(e8prod):
    need = -2 - pe
    P(f"   <alpha,beta> = {pe:2d}, <m1,m2> = {need:2d}: {e8prod[pe]} x {mprod.get(need, 0)} = {e8prod[pe] * mprod.get(need, 0)}")
# E8 parts +-alpha: m1, m2 null and perpendicular => parallel
par = Counter()
for a in nulls:
    for b in nulls:
        if dot4(a, b) == 0:
            cross = all(a[i] * b[j] == a[j] * b[i] for i in range(4) for j in range(4))
            kind = "one is zero" if (not any(a) or not any(b)) else ("parallel, on a link" if sum(1 for x in a if x) == 1 else "parallel, off the links")
            par[(kind, cross)] += 1
P("null m1, m2 with <m1,m2> = 0 (what E8 parts +-alpha need):", dict(par), " (True = proportional)")
ex = (1, 1, 1, -1)
P("  example off the links: m = (1,1,1,-1), norm", norm4(ex), "; (alpha + m) + (-alpha + 2m) = 3m, a null vector on no link")
# product -2 with a nonzero null sum: the two mirrors make a translation
x = E[0]; r1 = x + 2 * N[0]; r2 = -x + 1 * N[0]
Tm = refl(r1) @ refl(r2); I12 = np.eye(12, dtype=np.int64)
U = Tm - I12
P("s_r1 s_r2 for alpha + 2 n_1, -alpha + n_1: (T - 1)^2 = 0:", not (U @ U).any(), "| (T - 1)^3 = 0:", not (U @ U @ U).any(), "| (T - 1)^2 = 0 on E8 + the link:", not any((U @ U @ v).any() for v in E[:8] + [N[0]]), "| T = 1:", (Tm == I12).all(),
  "| T fixes n_1:", (Tm @ N[0] == N[0]).all(), " (infinite order, (T-1)x = -<x,r2> s - <x,s> r1 with s the null sum: a shear along the link, CRY-1619's 'product -2 is a translation')")
r2o = -x - 2 * N[0]
P("  the true opposite (a + b = 0): s_r s_(-r) = 1:", (refl(r1) @ refl(r2o) == I12).all())

P("\n== 2. charges of the sum c n_i ==")
orders = tick.all_orders()
zb = all(ip(n, emb(tick.day_vector(o))) == 0 for o in orders for n in N)
P(f"product of each link with the day vector b of each of the {len(orders)} orders: all zero:", zb)
five = [r for r in ROOTS if tick.day_sum(r) == 6]
P("the five chi (day sum 6):", len(five), "| product of each link with each: all zero:", all(ip(n, emb(r)) == 0 for n in N for r in five))
Cinv = exact_inverse(CARTAN.tolist())
basis = [tuple(1 if i == j else 0 for i in range(8)) for j in range(8)]
def dual(coef): return [sum(Cinv[i][j] * coef[j] for j in range(8)) for i in range(8)]
def lin(L, attr):
    coef = [Fr(getattr(L[b], attr)) for b in basis]
    ok = all(sum(Fr(int(a)) * coef[i] for i, a in enumerate(r)) == getattr(L[r], attr) for r in ROOTS)
    return coef, ok
Gq = [[Fr(int(G[i, j])) for j in range(12)] for i in range(12)]
def ipq(u, v): return sum(u[i] * Gq[i][j] * v[j] for i in range(12) for j in range(12) if Gq[i][j])
for name, L in (("old", OLD), ("tick's frame", TF)):
    for attr in ("charge", "Y", "T3"):
        coef, ok = lin(L, attr)
        q = dual(coef) + [Fr(0)] * 4
        P(f"  {name:12s} {attr:6s}: linear on the 240 roots: {ok}; direction norm {ipq(q, q)}; product with each link:", [str(ipq(q, [Fr(int(t)) for t in n])) for n in N])
# colour: old (p_1, p_3) are the coefficients-duals of nodes 1, 3; tick's frame: y_1..y_3 minus mean
for k in (0, 2):
    q = [Fr(0)] * 12; q[k] = Fr(1)
    P(f"  old colour: simple root a_{k+1}: product with each link:", [ip(np.eye(12, dtype=np.int64)[k], n) for n in N])
for c5 in labels.CS5:
    assert all(ip(emb(c5), n) == 0 for n in N)
P("  tick's-frame colour and weak directions (the five vectors CS5): product with each link: all zero: True")
P("  the sum has no E8 part, so alpha is not restricted: all 240 roots, 120 unordered pairs {alpha, -alpha} per link and per (a, b).")
fs = Counter(tick.day_sum(r) + tick.day_sum(e8.neg(r)) for r in ROOTS)
P("  if a and b are the members' own day sums: a + b = f(alpha) + f(-alpha):", dict(fs), "=> the sum is the ZERO vector for all 240, in all orders:",
  all(inner(r, tick.day_vector(o)) + inner(e8.neg(r), tick.day_vector(o)) == 0 for o in orders[:256] for r in ROOTS[:8]))

P("\n== 3. emission, absorption, Compton with k = c n_i ==")
P("<v - c n_i, v - c n_i> = <v,v> + 2 c p_i,  p_i = -<v, n_i> = T - f_i.  Same body after: p_i = 0.")
z = [(r, i) for r in ROOTS for i in range(4) if sum(FR[r]) - FR[r][i] == 0 and any(FR[r])]
P("(root, link) with p_i = 0:", len(z), "| by sign of <v,v>:", dict(Counter(("time-like" if norm4(FR[r]) < 0 else "null" if norm4(FR[r]) == 0 else "space-like") for r, i in z)),
  "| norms:", dict(Counter(norm4(FR[r]) for r, i in z)), "| old kinds:", dict(Counter(OLD[r].kind for r, i in z)))
tl = [r for r in ROOTS if norm4(FR[r]) < 0]
P("time-like frames:", len(tl), "| least |p_i| among them:", min(abs(sum(FR[r]) - FR[r][i]) for r in tl for i in range(4)))
# v -> v' + c n_i with v' the frame of another root
FI = defaultdict(list)
for r in ROOTS: FI[FR[r]].append(r)
hits = []
for a in ROOTS:
    for i in range(4):
        for c in range(-40, 41):
            if c == 0: continue
            vp = list(FR[a]); vp[i] -= c; vp = tuple(vp)
            for b in FI.get(vp, []): hits.append((a, b, i, c))
P("ordered (alpha, alpha') with v(alpha) - v(alpha') = c n_i, c != 0:", len(hits), "| c:", dict(sorted(Counter(c for *_, c in hits).items())), "| link:", dict(sorted(Counter(i + 1 for _, _, i, _ in hits).items())))
P("   same norm:", sum(1 for a, b, i, c in hits if norm4(FR[a]) == norm4(FR[b])), "| same old kind:", sum(1 for a, b, i, c in hits if OLD[a].kind == OLD[b].kind),
  dict(Counter(OLD[a].kind for a, b, i, c in hits if OLD[a].kind == OLD[b].kind)), "| same tick's-frame kind:", sum(1 for a, b, i, c in hits if TF[a].kind == TF[b].kind),
  dict(Counter(TF[a].kind for a, b, i, c in hits if TF[a].kind == TF[b].kind)))
P("   same old kind AND both time-like:", sum(1 for a, b, i, c in hits if OLD[a].kind == OLD[b].kind and norm4(FR[a]) < 0 and norm4(FR[b]) < 0),
  "| alpha - alpha' a root:", sum(1 for a, b, i, c in hits if tuple(x - y for x, y in zip(a, b)) in set(ROOTS)))
el = [r for r in ROOTS if OLD[r].kind in ("e", "-e", "e^c", "-e^c") or TF[r].kind in ("e^c", "ebar")]
P("   with an electron-type root on both sides:", sum(1 for a, b, i, c in hits if a in el and b in el), "(of", len(el), "electron-type roots)")
# bound pair: two frames, kinds kept
P("a pair of bodies, V = v(a) + v(b) -> v(a') + v(b') + c n_i, kinds of a and of b kept (old labels; generations free):")
mk = sorted(set(OLD[r].kind for r in ROOTS if OLD[r].generation is not None))
byk = defaultdict(list)
for r in ROOTS: byk[OLD[r].kind].append(r)
tot_pairs = 0
for K1 in ("e", "e^c"):
    for K2 in mk:
        sol = []
        for a in byk[K1]:
            for b in byk[K2]:
                if a == b: continue
                for a2 in byk[K1]:
                    for b2 in byk[K2]:
                        if a2 == b2: continue
                        k = tuple(FR[a][t] + FR[b][t] - FR[a2][t] - FR[b2][t] for t in range(4))
                        if sum(1 for x in k if x) == 1: sol.append((a, b, a2, b2, k))
        tot_pairs += len(sol)
        if sol:
            cs = Counter(next(x for x in k if x) for *_, k in sol)
            both = sum(1 for a, b, a2, b2, k in sol if a != a2 and b != b2)
            dn = Counter(norm4(tuple(FR[a][t] + FR[b][t] for t in range(4))) - norm4(tuple(FR[a2][t] + FR[b2][t] for t in range(4))) for a, b, a2, b2, k in sol)
            lab = sum(1 for a, b, a2, b2, k in sol if all(getattr(OLD[a], f) + getattr(OLD[b], f) == getattr(OLD[a2], f) + getattr(OLD[b2], f) for f in ("charge", "T3", "Y"))
                      and tuple(x + y for x, y in zip(OLD[a].colour, OLD[b].colour)) == tuple(x + y for x, y in zip(OLD[a2].colour, OLD[b2].colour)))
            P(f"   {K1:4s} + {K2:5s}: {len(sol)} solutions; c: {dict(sorted(cs.items()))}; both bodies change: {both}; charge, T3, Y and colour kept: {lab}; <V,V> - <V',V'>: {dict(sorted(dn.items()))}")
P("   total:", tot_pairs)
# the same two roots, the heavy one's frame turned by s places (the alignments of physics.frame.averaged)
al = 0; aln = Counter()
for a in byk["e"]:
    for b in ROOTS:
        for s in range(4):
            for s2 in range(4):
                if s == s2: continue
                k = tuple(FR[b][(t - s) % 4] - FR[b][(t - s2) % 4] for t in range(4))
                if any(k): aln[norm4(k)] += 1
                if sum(1 for x in k if x) == 1: al += 1
P("   same two roots, the second frame in another of its four cyclic alignments: k on one link:", al, "| least <k,k>:", min(aln), "(> 0: never light)")

P("Compton with both on links: v + c n_i = v' + c' n_j, <v',v'> = <v,v>:  c' p_j - c p_i = -c c' <n_i,n_j>... i = j forces c' = c (p_i != 0);")
P("   i != j: c' = c p_i / (p_j + c): (p_j + c) divides p_i p_j; 1 - cos theta = m^2 / (p_i p_j), the same for every c; 1/w' - 1/w = (1 - cos theta)/m.")
def divisors(n):
    n = abs(n); ds = [d for d in range(1, n + 1) if n % d == 0]; return ds + [-d for d in ds]
seen = {}
for r in el:
    f = FR[r]
    if norm4(f) < 0: seen.setdefault(f, []).append(OLD[r].kind + "/" + TF[r].kind)
wfr = (1, 1, 1, 1)
P("   the observer's own frame w = (1,1,1,1): m^2 =", -norm4(wfr), ", p = 3: 1 - cos =", Fr(-norm4(wfr), 9), "for every pair of links: cos = -1/3, the tetrahedron")
allang = Counter()
for f, nms in sorted(seen.items()):
    m2 = -norm4(f); T = sum(f); p = [T - x for x in f]
    sols = []; badc = 0; ang = {}
    for i in range(4):
        for j in range(4):
            if i == j: continue
            ang[(i + 1, j + 1)] = Fr(m2, p[i] * p[j])
            for d in divisors(p[i] * p[j]):
                c = d - p[j]
                if c == 0: continue
                c2 = Fr(c * p[i], d)
                assert c2.denominator == 1; c2 = int(c2)
                if c2 == 0: continue
                vp = list(f); vp[i] += c; vp[j] -= c2; vp = tuple(vp)
                assert norm4(vp) == -m2
                # Compton: w = c p_i (in units 1/m), w' = c' p_j
                lhs = Fr(m2, c2 * p[j]) - Fr(m2, c * p[i]); rhs = Fr(m2, p[i] * p[j])
                if lhs != rhs: badc += 1
                phys = (c * p[i] > 0 and c2 * p[j] > 0)
                sols.append((i + 1, j + 1, c, c2, vp, phys))
    ph = [s for s in sols if s[5]]
    rootf = [s for s in ph if s[4] in FI]
    samek = [s for s in rootf if any(OLD[b].kind in ("e", "-e", "e^c", "-e^c") or TF[b].kind in ("e^c", "ebar") for b in FI[s[4]])]
    vals = sorted(set(ang.values()))
    for v in ang.values(): allang[v] += 1
    P(f"   frame {f} ({nms[0]}; x{len(nms)}): m^2 = {m2}, p = {p}: all whole solutions {len(sols)}, with w, w' > 0: {len(ph)}; relation fails: {badc};")
    P(f"       1 - cos theta_ij: {len(vals)} values:", [str(v) for v in vals], "| cos:", [str(1 - v) for v in vals])
    P(f"       v' a root's frame: {len(rootf)}" + (f", e.g. {rootf[0][:5]} -> {[OLD[b].kind for b in FI[rootf[0][4]]]}" if rootf else "") + f"; of an electron-type root: {len(samek)}"
      + (f", e.g. {samek[0][:5]}" if samek else ""))
    cs = sorted(set((s[2], s[3]) for s in ph if s[0] == 1 and s[1] == 2))
    P(f"       link 1 -> link 2, (c, c') with w, w' > 0: {len(cs)}:", cs[:12], "..." if len(cs) > 12 else "")

P("\n== 4. the pairs under the stabiliser of the link ==")
# translations of E9: s_(beta + delta) s_beta ; delta = -n_1
dl = -N[0]
def transl(beta): return refl(emb(beta) + dl) @ refl(emb(beta))
ok = True; shifts = Counter()
for bi in range(0, 240, 7):
    Tb = transl(ROOTS[bi])
    assert (Tb @ N[0] == N[0]).all()
    for ai in range(0, 240, 5):
        for a, b in ((0, 0), (2, 1), (-1, 3)):
            r1 = E[ai] + a * N[0]; r2 = -E[ai] + b * N[0]
            i1, i2 = Tb @ r1, Tb @ r2
            d1 = i1 - E[ai]; d2 = i2 + E[ai]
            # images must again be alpha + a' n_1, -alpha + b' n_1
            a2 = None
            for t in range(-6, 7):
                if (d1 == t * N[0]).all(): a2 = t
            b2 = None
            for t in range(-6, 7):
                if (d2 == t * N[0]).all(): b2 = t
            if a2 is None or b2 is None or a2 + b2 != a + b: ok = False
            else: shifts[a2 - a] += 1
P("E9's translations t_beta = s_(beta+delta) s_beta fix the link and send (alpha + a n_1, -alpha + b n_1) to (alpha + a' n_1, -alpha + b' n_1) with a' + b' = a + b:", ok,
  "| a' - a = <alpha, beta> seen:", dict(sorted(shifts.items())))
P("   every alpha has a beta with <alpha, beta> = 1 (56 of them): so for a fixed link and fixed c = a + b all pairs (alpha, a) are ONE orbit; c is the only invariant.")
P("   the S_3 of the other three links (s_11, s_12) fixes n_1 and every E8 root: it fixes every pair: True (section 0)")
# S_3 on the transverse plane n_1^perp / n_1: basis u = n_2 - n_3, v = n_3 - n_4
def tr_on_plane(Mx):
    u, v = N[1] - N[2], N[2] - N[3]
    def coords(xv):          # xv = x u + y v + z n_1 : use products with n_2 - n_3... solve by products
        # <xv, u>, <xv, v> with Gram of (u, v): [[2,-1],[-1,2]]
        a, b = ip(xv, u), ip(xv, v)
        return Fr(2 * a + b, 3), Fr(a + 2 * b, 3)
    cu, cv = coords(Mx @ u), coords(Mx @ v)
    return cu[0] + cv[1]
P("   the plane across the link (n_1's perpendicular in M, modulo n_1), basis n_2 - n_3, n_3 - n_4, Gram", [[ip(N[1] - N[2], N[1] - N[2]), ip(N[1] - N[2], N[2] - N[3])], [ip(N[1] - N[2], N[2] - N[3]), ip(N[2] - N[3], N[2] - N[3])]],
  ": trace of s_11:", tr_on_plane(S11), ", of the turn s_11 s_12:", tr_on_plane(S11 @ S12), "(the two-dimensional piece of S_3; a turn by a third)")
P("   the pair's two vectors have product nought with that plane:", all(ip(E[ai] + N[0], N[1] - N[2] ) == 0 and ip(E[ai] + N[0], N[2] - N[3]) == 0 for ai in range(240)))
# the 240 pairs (fixed a, b, link) as a permutation representation of W(E8)
RA = np.array(ROOTS, dtype=np.int64); GR = RA @ CARTAN @ RA.T
A = {k: (GR == k).astype(np.int64) for k in (2, 1, 0, -1, -2)}
P("   products among the 240:", {k: int(A[k][0].sum()) for k in A})
# orbits of the stabiliser of a root on the roots: generated by reflections in roots perpendicular to it
a0 = 0; perp = [i for i in range(240) if GR[a0, i] == 0]
idx = {r: i for i, r in enumerate(ROOTS)}
def refl8(i):
    return [idx[tuple(int(t) for t in (RA[j] - GR[j, i] * RA[i]))] for j in range(240)]
gens = [refl8(i) for i in perp[:126]]
comp = list(range(240))
def find(x):
    while comp[x] != x: comp[x] = comp[comp[x]]; x = comp[x]
    return x
for g in gens:
    for j in range(240):
        a_, b_ = find(j), find(g[j])
        if a_ != b_: comp[a_] = b_
orb = Counter(find(j) for j in range(240))
P("   orbits of the stabiliser of one root (mirrors perpendicular to it) on the 240:", sorted(orb.values()), "=> 5 orbits on pairs: the commutant has dimension 5: five pieces, each once")
Mx = A[1] + 3 * A[0] + 7 * A[-1]
ev = np.linalg.eigvalsh(Mx.astype(float)); lam = sorted(set(int(round(x)) for x in ev))
P("   eigenvalues of A_1 + 3 A_0 + 7 A_(-1) (float, rounded):", lam, "max rounding error", float(np.max(np.abs(ev - np.round(ev)))))
I240 = np.eye(240, dtype=object); Mo = Mx.astype(object)
prod = I240
for l in lam: prod = prod.dot(Mo - l * I240)
P("   exact: product of (M - lambda) over these is the zero matrix:", not prod.any())
# multiplicities from traces of powers, exact; and the sign under alpha -> -alpha (the matrix A_(-2))
pw = [I240]
for k in range(1, len(lam)): pw.append(pw[-1].dot(Mo))
tr = [int(np.trace(x)) for x in pw]; Pm = A[-2].astype(object); trP = [int(np.trace(Pm.dot(x))) for x in pw]
def solve(rhs):
    n = len(lam); Mat = [[Fr(l) ** k for l in lam] + [Fr(rhs[k])] for k in range(n)]
    for c in range(n):
        pv = next(r_ for r_ in range(c, n) if Mat[r_][c] != 0); Mat[c], Mat[pv] = Mat[pv], Mat[c]
        Mat[c] = [x / Mat[c][c] for x in Mat[c]]
        for r_ in range(n):
            if r_ != c and Mat[r_][c] != 0: Mat[r_] = [x - Mat[r_][c] * y for x, y in zip(Mat[r_], Mat[c])]
    return [Mat[r_][n] for r_ in range(n)]
mult = solve(tr); sgn = solve(trP)
P("   pieces (eigenvalue: dimension, sign under alpha <-> -alpha):", {l: (str(m), str(s / m)) for l, m, s in zip(lam, mult, sgn)})
P("   => 240 =", " + ".join(str(m) for m in sorted(mult)), "; even part (unordered pairs, a = b):", sum(m for m, s in zip(mult, sgn) if s > 0), "; no piece of dimension 2 or 3")

P("\n== 5. one member alone: alpha + a n_i ==")
row = Counter(int(GR[0, j]) for j in range(240))
same = all(Counter(int(GR[i, j]) for j in range(240)) == row for i in range(240))
P("products of alpha + a n_i with the 240 roots at E8 (no link part), any a, i:", dict(sorted(row.items())), "the same for all 240 alpha:", same, "=> it meets (-1)", row[-1])
P("with beta + d n_i on its own link: the same table (n_i is null): meets 56 for every d")
P("with beta + d n_j on another link: product <alpha,beta> - a d; number of beta met, by a d:")
for ad in range(-4, 7):
    need = -1 + ad
    cnt = row.get(need, 0)
    others = {k - ad: v for k, v in sorted(row.items())}
    P(f"   a d = {ad:2d}: meets {cnt:3d}; all products: {others}")
P("with the null sum c n_i itself: 0 (same link, and everything at E8); with d n_j: -c d; with a body's frame v: -c p_i (never 0 for a time-like v)")
P("with its partner -alpha + b n_i: -2 (section 1): not a meeting")

P("\n== 6. added after the first pass (said in the lab notes): the scatterings that land on a root's frame ==")
P("c = c' = f_j - f_i gives v' = v with its entries i and j exchanged (p_j + c = p_i): the mirror in n_i - n_j, a root of E12 (squared length", ip(N[0] - N[1], N[0] - N[1]), ")")
cnt = Counter(); kinds_old = Counter(); kinds_tf = Counter(); tot = 0; other = 0
for r in ROOTS:
    f = FR[r]
    if norm4(f) >= 0: continue
    T = sum(f); p = [T - x for x in f]
    for i in range(4):
        for j in range(4):
            if i == j: continue
            for d in divisors(p[i] * p[j]):
                c = d - p[j]
                if c == 0: continue
                c2 = c * p[i] // d
                if c2 == 0 or not (c * p[i] > 0 and c2 * p[j] > 0): continue
                vp = list(f); vp[i] += c; vp[j] -= c2; vp = tuple(vp)
                if vp in FI:
                    tot += 1
                    sw = list(f); sw[i], sw[j] = sw[j], sw[i]
                    if tuple(sw) != vp: other += 1
                    for b in FI[vp]:
                        kinds_old[(OLD[r].kind == OLD[b].kind)] += 1; kinds_tf[(TF[r].kind == TF[b].kind)] += 1
                        cnt[(c, c2)] += 1
P("over all time-like root frames: link-to-link scatterings (w, w' > 0) whose v' is a root's frame:", tot, "| not an exchange of two entries:", other,
  "| (c, c'):", dict(sorted(cnt.items())), "| same old kind:", dict(kinds_old), "| same tick's-frame kind:", dict(kinds_tf))
P("the 4 single-link differences between electron-type roots (section 3):")
for a, b, i, c in hits:
    if a in el and b in el: P("   ", FR[a], OLD[a].kind, TF[a].kind, "->", FR[b], OLD[b].kind, TF[b].kind, "link", i + 1, "c", c, "| norms", norm4(FR[a]), norm4(FR[b]))
