"""Run 1964, part A: the kinematics of a body giving off, taking in and scattering light on the four null links.  Exact.
   .venv/bin/python sims/run1964/run.py > sims/run1964/out.txt"""
import sys, os, itertools
from fractions import Fraction as Fr
from collections import Counter, defaultdict
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
import numpy as np
from physics import e8, tick, labels, frame as fm
from physics.e8 import ROOTS, inner, CARTAN, exact_inverse

P = print
def norm4(a):            # <x,x> for x = sum a_i n_i, Gram 1 - J
    a = [int(x) for x in a]; return sum(x * x for x in a) - sum(a) ** 2
def dot4(a, b):
    return sum(int(x) * int(y) for x, y in zip(a, b)) - sum(int(x) for x in a) * sum(int(y) for y in b)

FR = {r: tuple(int(x) for x in fm.frame(r)) for r in ROOTS}
OLD = {r: labels.old_label(r) for r in ROOTS}
TF = {r: labels.tick_frame_label(r) for r in ROOTS}
RSET = set(ROOTS)
add = lambda a, b: tuple(x + y for x, y in zip(a, b))
sub = lambda a, b: tuple(x - y for x, y in zip(a, b))

P("== 0. the frame is linear in the root ==")
basis = [tuple(1 if i == j else 0 for i in range(8)) for j in range(8)]
# b_i with frame_i(alpha) = <alpha, b_i>: solve from the simple roots (they are roots)
Bm = np.array([FR[b] for b in basis], dtype=np.int64)            # 8 x 4: frame of simple root j
lin = all(tuple(int(x) for x in np.array(r, dtype=np.int64) @ Bm) == FR[r] for r in ROOTS)
P("frame(alpha) = sum_j c_j frame(a_j) on all 240 roots:", lin, "| rank of the map E8 -> M:", np.linalg.matrix_rank(Bm))
Tfun = Bm.sum(axis=1)
P("own time T(alpha) = sum_j c_j t_j with t =", tuple(int(x) for x in Tfun))
P("T by old kind:", dict(sorted(Counter((OLD[r].kind, sum(FR[r])) for r in ROOTS).items())))
P("T by tick's-frame kind:", dict(sorted(Counter((TF[r].kind, sum(FR[r])) for r in ROOTS).items())))
# is T a combination of the standard labels?
def fit(cols, y):
    A = np.array(cols, dtype=float).T; sol, res, rk, _ = np.linalg.lstsq(A, np.array(y, dtype=float), rcond=None)
    return sol, float(np.max(np.abs(A @ sol - y)))
for name, L in (("old", OLD), ("tick", TF)):
    cols = [[float(L[r].Y) for r in ROOTS], [float(L[r].T3) for r in ROOTS]]
    sol, err = fit(cols, [sum(FR[r]) for r in ROOTS])
    P(f"  T = a Y + b T3 ({name} labels): a, b = {sol.round(6)}, worst error {err:.3g}")
    sol, err = fit(cols, [FR[r][0] for r in ROOTS])
    P(f"  f = a Y + b T3 ({name} labels): a, b = {sol.round(6)}, worst error {err:.3g}")
norms = Counter(norm4(FR[r]) for r in ROOTS)
P("norms <v,v> of the 240 frames:", dict(sorted(norms.items())))
P("frames that are null:", sum(1 for r in ROOTS if norm4(FR[r]) == 0 and any(FR[r])), "| zero frames:", sum(1 for r in ROOTS if not any(FR[r])))

P("\n== 1. the null vectors of M (a_1..a_4 whole, e2(a) = 0) ==")
Bx = 8
nulls = [a for a in itertools.product(range(-Bx, Bx + 1), repeat=4) if any(a) and norm4(a) == 0]
from math import gcd
prim = [a for a in nulls if gcd(gcd(abs(a[0]), abs(a[1])), gcd(abs(a[2]), abs(a[3]))) == 1]
cls = Counter(tuple(sorted(a if sum(a) > 0 else tuple(-x for x in a), reverse=True)) for a in prim)
P(f"box |a_i| <= {Bx}: {len(nulls)} null vectors, {len(prim)} primitive, in {len(cls)} classes up to order and sign:")
for c, n in sorted(cls.items(), key=lambda t: (sum(t[0]), t[0])):
    P("  ", c, "T =", sum(c), "x", n)
single = [a for a in nulls if sum(1 for x in a if x) == 1]
P("single links f n_i among them:", len(single))

P("\n== 2. P1 and P2a: alpha -> alpha' + k, k = v(alpha) - v(alpha') null and not zero, all 240 x 240 ==")
hits = []
for a in ROOTS:
    for b in ROOTS:
        if a == b: continue
        k = sub(FR[a], FR[b])
        if any(k) and norm4(k) == 0:
            hits.append((a, b, k))
P("ordered pairs with k null, nonzero:", len(hits))
same = [(a, b, k) for a, b, k in hits if norm4(FR[a]) == norm4(FR[b])]
P("  of these with <v,v> = <v',v'> (P1: 'the same body'):", len(same), "| by sign of <v,v>:", dict(Counter(("time-like" if norm4(FR[a]) < 0 else "space-like" if norm4(FR[a]) > 0 else "null/zero") for a, b, k in same)))
P("  P1 time-like only:", sum(1 for a, b, k in same if norm4(FR[a]) < 0), "(predicted 0)")
P("  k on a single link:", sum(1 for a, b, k in hits if sum(1 for x in k if x) == 1))
P("  alpha - alpha' is a root:", sum(1 for a, b, k in hits if sub(a, b) in RSET), "| <alpha,alpha'>:", dict(Counter(inner(a, b) for a, b, k in hits)))
P("  T(k) = T - T':", dict(sorted(Counter(sum(k) for a, b, k in hits).items())))
P("  k classes:", dict(Counter(tuple(sorted(k if sum(k) > 0 else tuple(-x for x in k), reverse=True)) for a, b, k in hits)))
P("  (norm v, norm v') :", dict(sorted(Counter((norm4(FR[a]), norm4(FR[b])) for a, b, k in hits).items())))
P("  old kinds alpha -> alpha':"); 
for (x, y), n in sorted(Counter((OLD[a].kind, OLD[b].kind) for a, b, k in hits).items(), key=lambda t: -t[1])[:40]: P("     ", x, "->", y, n)
P("  tick's-frame kinds alpha -> alpha':")
for (x, y), n in sorted(Counter((TF[a].kind, TF[b].kind) for a, b, k in hits).items(), key=lambda t: -t[1])[:40]: P("     ", x, "->", y, n)
P("  charge carried off, Q(alpha) - Q(alpha'): old:", dict(sorted(Counter(str(OLD[a].charge - OLD[b].charge) for a, b, k in hits).items())), "| tick:", dict(sorted(Counter(str(TF[a].charge - TF[b].charge) for a, b, k in hits).items())))
neutral_old = [(a, b, k) for a, b, k in hits if OLD[a].charge == OLD[b].charge and OLD[a].colour == OLD[b].colour]
neutral_tf = [(a, b, k) for a, b, k in hits if TF[a].charge == TF[b].charge and TF[a].colour == TF[b].colour]
P("  with k carrying no electric charge and no colour: old", len(neutral_old), dict(Counter((OLD[a].kind, OLD[b].kind) for a, b, k in neutral_old)), "| tick", len(neutral_tf), dict(Counter((TF[a].kind, TF[b].kind) for a, b, k in neutral_tf)))
allz_old = [h for h in neutral_old if OLD[h[0]].T3 == OLD[h[1]].T3 and OLD[h[0]].Y == OLD[h[1]].Y]
allz_tf = [h for h in neutral_tf if TF[h[0]].T3 == TF[h[1]].T3 and TF[h[0]].Y == TF[h[1]].Y]
P("  with k carrying none of colour, T3, Y: old", len(allz_old), "| tick", len(allz_tf))
# same kind, other generation; the 24 orders
C4 = tick.turn_of_four()
gp = [(a, e8.act(np.linalg.matrix_power(C4, i), a)) for a in ROOTS for i in (1, 2, 3)]
gp = [(a, b) for a, b in gp if a != b]
P("a root and its other generations (its images under the turn of four):", len(gp), "pairs; T(k) values", set(sum(sub(FR[a], FR[b])) for a, b in gp), "; least <k,k>:", min(norm4(sub(FR[a], FR[b])) for a, b in gp), "(> 0: never light)")
mm = [(a, b, k) for a, b, k in hits if OLD[a].generation is not None and OLD[b].generation is not None]
P("of the 1216, both roots matter (old labels):", len(mm), "; generation of alpha' minus that of alpha, mod 4:", dict(Counter((abs(OLD[b].generation) - abs(OLD[a].generation)) % 4 for a, b, k in mm)), "; same sign of generation (particle to particle):", sum(1 for a, b, k in mm if OLD[a].generation * OLD[b].generation > 0))
P("   (as unordered pairs {alpha, -alpha'} with a null sum these are run 1924's 608 null pairs, CRY-1520 (3): reproduced)")
P("of the 1216, old kind names equal:", sum(1 for a, b, k in hits if OLD[a].kind == OLD[b].kind), dict(Counter(OLD[a].kind for a, b, k in hits if OLD[a].kind == OLD[b].kind)))
P("with an electron-type root (old e, e^c, opposites) on either side:", dict(Counter((OLD[a].kind, OLD[b].kind) for a, b, k in hits if OLD[a].kind.strip('-') in ('e', 'e^c') or OLD[b].kind.strip('-') in ('e', 'e^c'))))
P("with a tick's-frame e^c or its opposite on either side:", dict(Counter((TF[a].kind, TF[b].kind) for a, b, k in hits if TF[a].kind in ('e^c', 'ebar') or TF[b].kind in ('e^c', 'ebar'))))
mn = min(norm4(sub(FR[a], tuple(FR[a][i] for i in p))) for a in ROOTS for p in itertools.permutations(range(4)) if tuple(FR[a][i] for i in p) != FR[a])
P("the same root in another of the 24 orders of its four frames: least <k,k> =", mn, "(> 0: never light)")
# P1 in the lattice at large: v' any lattice vector of the same norm
def el_roots():
    out = {}
    for r in ROOTS:
        if OLD[r].kind in ("e", "-e", "e^c", "-e^c"): out[r] = "old " + OLD[r].kind + " gen " + str(OLD[r].generation)
    for r in ROOTS:
        if TF[r].kind in ("e^c", "ebar"): out[r] = out.get(r, "") + " | tick " + TF[r].kind
    return out
EL = el_roots()
P("\nelectron-type roots (old e, e^c and opposites; tick's-frame e^c and opposite):", len(EL))
seenf = {}
for r, nm in EL.items():
    seenf.setdefault((FR[r], norm4(FR[r])), []).append(nm)
for (f, n), nms in sorted(seenf.items()): P("  frame", f, "T =", sum(f), "<v,v> =", n, "f(day) =", f[0], "x", len(nms), "e.g.", nms[0])
cnt = 0
for (f, n) in seenf:
    for k in nulls:
        if norm4(sub(f, k)) == n: cnt += 1
P("P1 in the lattice at large: (electron frame v, null k in the box) with <v-k, v-k> = <v,v>:", cnt, "(predicted 0 for time-like v)")
sl = [r for r in ROOTS if norm4(FR[r]) > 0]
c2 = Counter()
for r in sl:
    for k in nulls:
        if dot4(FR[r], k) == 0: c2[(OLD[r].kind)] += 1
P("space-like frames:", len(sl), "| pairs (space-like v, null k in the box) with <v,k> = 0 (v - k has v's norm):", sum(c2.values()), dict(c2))

P("\n== 3. P2b: two bodies, v1 + v2 = v1' + v2' + k ==")
P("the frame is linear, so k = v(alpha1 + alpha2 - alpha1' - alpha2'): if the eight labels are kept, k = 0. (exact, from section 0)")
FA = np.array([FR[r] for r in ROOTS], dtype=np.int64)
iu = np.triu_indices(240)
S2 = FA[iu[0]] + FA[iu[1]]                                    # unordered outgoing pairs
kinds = [OLD[r].kind for r in ROOTS]; tkinds = [TF[r].kind for r in ROOTS]
def chg(L, r): return (L[r].charge, L[r].T3, L[r].Y)
el_old_e = [r for r in ROOTS if OLD[r].kind == "e"]
for second in ("u", "d", "e", "nu", "-e", "u^c"):
    tot = keepk = keepq = keepall = 0; tk = Counter()
    for a in el_old_e:
        for b in [r for r in ROOTS if OLD[r].kind == second]:
            if a == b: continue
            K = (np.array(FR[a]) + np.array(FR[b]))[None, :] - S2
            nz = K.any(axis=1); nl = (K * K).sum(axis=1) - K.sum(axis=1) ** 2 == 0
            idx = np.nonzero(nz & nl)[0]
            tot += len(idx)
            for j in idx:
                c, d = ROOTS[iu[0][j]], ROOTS[iu[1][j]]
                if sorted((OLD[c].kind, OLD[d].kind)) == sorted(("e", second)): keepk += 1
                qin = OLD[a].charge + OLD[b].charge; qout = OLD[c].charge + OLD[d].charge
                if qin == qout:
                    keepq += 1
                    if OLD[a].T3 + OLD[b].T3 == OLD[c].T3 + OLD[d].T3 and OLD[a].Y + OLD[b].Y == OLD[c].Y + OLD[d].Y and add(a, b)[0:1] is not None:
                        pa = e8.labels_p(a); pb = e8.labels_p(b); pc = e8.labels_p(c); pd = e8.labels_p(d)
                        if (pa[0] + pb[0], pa[2] + pb[2]) == (pc[0] + pd[0], pc[2] + pd[2]): keepall += 1
                tk[int(K[j].sum())] += 1
    P(f"  e (old, 4 generations) with {second:4s}: solutions with k null, nonzero: {tot}; keeping both kinds: {keepk}; keeping electric charge: {keepq}; keeping colour, T3 and Y: {keepall}; T(k): {dict(sorted(tk.items()))}")

P("\n== 4. P2c: light scattered by a body, v + k = v' + k' (Compton) ==")
P("identity of the form: <v',v'> = <v,v> and k, k' null  =>  <v, k - k'> = <k, k'>;  with m^2 = -<v,v>, w = -<v,k>/m, w' = -<v,k'>/m, <k,k'> = -w w'(1 - cos th):")
P("   1/w' - 1/w = (1 - cos th)/m   (Compton's relation, in the units of the form)")
done = set()
for (f, n) in sorted(seenf):
    key = (n, tuple(sorted(abs(x) for x in f)))
    if n >= 0 or key in done: continue
    done.add(key)
    m2 = -n
    # (i) v' a root's frame of the same norm
    ci = 0; ex = []
    for r in ROOTS:
        if norm4(FR[r]) != n or FR[r] == f: continue
        for k in nulls:
            kp = sub(add(f, k), FR[r])
            if any(kp) and norm4(kp) == 0 and dot4(f, k) < 0 and dot4(f, kp) < 0: ci += 1; ex.append((k, FR[r], kp))
    # (ii) v' any lattice vector of the same norm, k on a single link with the frame's own day sum, and k all nulls in a small box
    cii = 0; bad = 0; table = Counter(); R = 8
    ks = [k for k in nulls if max(abs(x) for x in k) <= 4]
    for k in ks:
        vk = dot4(f, k)
        if vk >= 0: continue                     # light on the body's side of the cone (w > 0)
        for d in itertools.product(range(-R, R + 1), repeat=4):
            if not any(d): continue
            vp = add(f, d)
            if norm4(vp) != n: continue
            kp = sub(k, d)
            if not any(kp) or norm4(kp) != 0: continue
            vkp = dot4(f, kp); kk = dot4(k, kp)
            cii += 1
            lhs = Fr(-m2, vkp) + Fr(m2, vk)              # m (1/w' - 1/w)
            rhs = Fr(-kk * m2, vk * vkp)                 # 1 - cos th
            if lhs != rhs or vk - vkp != kk: bad += 1
            if sum(1 for x in k if x) == 1: table[(k, str(rhs), str(Fr(vk, vkp)))] += 1
    P(f"  frame {f}: m^2 = {m2}; (i) v' another root's frame of the same norm (one frame for each set of |f_i|; k and k' on the body's side of the cone), k in the box of {len(nulls)}: {ci} solutions" + (f", e.g. k={ex[0][0]}, v'={ex[0][1]}, k'={ex[0][2]}" if ex else ""))
    P(f"     (ii) v' any lattice vector of norm {n} within {R} of v, k among {len(ks)} null vectors |a_i| <= 4: {cii} scatterings; Compton's relation fails on {bad}")
    sing = sorted(set((t[1], t[2]) for t in table), key=lambda t: Fr(t[0]))
    P(f"     for k on a single link: {len(sing)} values of (1 - cos th, w/w'):", sing[:14], "..." if len(sing) > 14 else "")

P("\n== 5. P3: which neutral object could be 'the photon'? ==")
Cinv = exact_inverse(CARTAN.tolist())
def dual(coef):          # vector q with <alpha, q> = sum coef_k c_k(alpha)
    return [sum(Cinv[i][j] * coef[j] for j in range(8)) for i in range(8)]
def n8(q): return sum(q[i] * int(CARTAN[i, j]) * q[j] for i in range(8) for j in range(8))
qo = dual([Fr(0), Fr(1), Fr(0), Fr(-4, 3), Fr(1), Fr(0), Fr(0), Fr(0)])
assert all(sum(Fr(int(a)) * int(CARTAN[i, j]) * qo[j] for i, a in enumerate(r) for j in range(8)) == OLD[r].charge for r in ROOTS)
P("old labels: the electric-charge direction q (Q(alpha) = <alpha, q>) =", [str(x) for x in qo], "<q,q> =", n8(qo), "; a root has norm 2 and whole coordinates: not a root")
vq = [sum(qo[j] * int(Bm[j, i]) for j in range(8)) for i in range(4)]
P("   its frame v(q) =", [str(x) for x in vq], "<v(q),v(q)> =", sum(x * x for x in vq) - sum(vq) ** 2, "T(q) =", sum(vq))
# tick's frame: Q = T3 + Y linear in the root: get its coefficients from the simple roots
coef = [TF[b].charge for b in basis]
assert all(sum(Fr(int(a)) * coef[i] for i, a in enumerate(r)) == TF[r].charge for r in ROOTS)
qt = dual(coef)
P("tick's-frame labels: q =", [str(x) for x in qt], "<q,q> =", n8(qt))
vq = [sum(qt[j] * int(Bm[j, i]) for j in range(8)) for i in range(4)]
P("   its frame v(q) =", [str(x) for x in vq], "<v(q),v(q)> =", sum(x * x for x in vq) - sum(vq) ** 2, "T(q) =", sum(vq))
P("tick's frame: Y = -f/6 on all 240 roots:", all(TF[r].Y == Fr(-FR[r][0], 6) for r in ROOTS), "=> every light f n_i (f != 0) carries hypercharge")
for name, L in (("old", OLD), ("tick", TF)):
    col0 = (0, 0) if name == "old" else "1"
    neut = [r for r in ROOTS if L[r].charge == 0 and L[r].colour == col0]
    P(f"  {name} labels: roots with no electric charge and no colour: {len(neut)}:", dict(Counter((L[r].kind, FR[r][0], str(L[r].T3), str(L[r].Y)) for r in neut)))
    allz = [r for r in neut if L[r].T3 == 0 and L[r].Y == 0]
    P(f"     with T3 = Y = 0 as well: {len(allz)}; their day sums f: {dict(Counter(FR[r][0] for r in allz))}; their frames null: {sum(1 for r in allz if any(FR[r]) and norm4(FR[r]) == 0)}; norms {dict(Counter(norm4(FR[r]) for r in allz))}")
P("the reading 'a chi and its opposite, one staying, one leaving': alpha -> (alpha + beta) + (-beta), <alpha, beta> = -1")
P("   labels: kept identically (beta - beta = 0). The one that leaves carries the labels -beta, never none (a root is not zero).")
for nm_sel, sel in (("old e", [r for r in ROOTS if OLD[r].kind == "e"]), ("tick e^c", [r for r in ROOTS if TF[r].kind == "e^c"])):
    L = OLD if nm_sel.startswith("old") else TF
    tot = stay = stay_light = 0; fr_null = 0; kc = Counter(); eq = 0
    for a in sel:
        for b in ROOTS:
            if inner(a, b) != -1: continue
            tot += 1
            ap = add(a, b); leave = tuple(-x for x in b)
            if any(FR[leave]) and norm4(FR[leave]) == 0: fr_null += 1
            one = (FR[leave][0], 0, 0, 0)
            if FR[leave] == one: eq += 1
            if L[ap].kind == L[a].kind:
                stay += 1
                if FR[leave][0] != 0: stay_light += 1
                kc[(str(L[leave].kind), FR[leave][0], norm4(FR[leave]))] += 1
    P(f"   {nm_sel}: {len(sel)} roots, {tot} (alpha, beta); the body's frame changes by v(beta): the four-frame of the leaving one is null in {fr_null}, is on a single link (f, 0, 0, 0) in {eq} (these are the zero frame);")
    P(f"      the body keeps its kind in {stay}; of these the leaving one has a day sum (is light on one link) in {stay_light}; leaving kinds (kind, f, <v,v>): {dict(kc)}")

P("\n== 6. the 200 of section 2 that carry off no colour, T3 or Y (tick's-frame labels) ==")
P("charge of the body:", dict(sorted(Counter(str(TF[a].charge) for a, b, k in allz_tf).items())), "| <alpha,alpha'>:", dict(Counter(inner(a, b) for a, b, k in allz_tf)), "| <alpha-alpha', alpha-alpha'>:", dict(Counter(4 - 2 * inner(a, b) for a, b, k in allz_tf)))
P("k classes:", dict(Counter(tuple(sorted(k if sum(k) > 0 else tuple(-x for x in k), reverse=True)) for a, b, k in allz_tf)), "| norms (v, v'):", dict(sorted(Counter((norm4(FR[a]), norm4(FR[b])) for a, b, k in allz_tf).items())))
P("generation label (place on the ring of five) of alpha -> alpha':", dict(Counter((str(TF[a].generation), str(TF[b].generation)) for a, b, k in allz_tf).most_common(12)), "...")
P("same generation label:", sum(1 for a, b, k in allz_tf if TF[a].generation == TF[b].generation))
P("day sums f(alpha), f(alpha') equal (Y kept):", all(FR[a][0] == FR[b][0] for a, b, k in allz_tf), "=> k has no part on link 1: k is never the body's own one-link light f n_1;  k's first entry:", set(k[0] for a, b, k in allz_tf))
lep = [(a, b, k) for a, b, k in allz_tf if TF[a].kind in ("L", "Lbar")]
P("lepton doublets among them:", len(lep), "with charges", dict(Counter(str(TF[a].charge) for a, b, k in lep)))
