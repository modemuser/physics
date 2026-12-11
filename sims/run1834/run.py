"""Run 1834: where one meets two (exact, all 256 orders where cheap)."""
import json, os, sys, itertools, random
from collections import Counter, defaultdict
from fractions import Fraction as F
import numpy as np, sympy as sp, math
src = open("<local-path>").read().split("\ndef so10_analysis")[0]
exec(src)
HERE = "<local-path>"
rng = random.Random(1834)
I8 = np.eye(8, dtype=np.int64)
OUT = {}
BITS = list(itertools.product((0, 1), repeat=8))

# ---------- 1. arithmetic
def ordmod(a, p):
    k, x = 1, a % p
    while x != 1: x = x * a % p; k += 1
    return k
OUT["arith"] = {p: dict(phi=sp.totient(p), ord2=ordmod(2, p) if p > 2 else None) for p in (3, 5)}
def binexp(p, n=16):
    r, s = 1, ""
    for _ in range(n): r *= 2; s += str(r // p); r %= p
    return s
OUT["binary_1_over_p"] = {p: binexp(p) for p in (2, 3, 5)}
x = sp.symbols("x")
OUT["charpoly"] = str(sp.factor(sp.cyclotomic_poly(1, x) * sp.cyclotomic_poly(2, x) * sp.cyclotomic_poly(3, x) * sp.cyclotomic_poly(5, x)))

def vec_basis(A):
    """integer basis (columns) adapted to the clocks: b, gamma, 2 roots of V3, 4 roots of V5, plus component data"""
    Rp = A["Rp"]; P = A["P"]
    return Rp

def isos(roots_idx, rk):
    """all linear isometries (as maps on root vectors) of a root system: list of tuples images of a fixed simple system"""
    sm = simple_system(sorted(roots_idx), rng)
    Gs = [[ip1(R[a], R[b]) for b in sm] for a in sm]
    cands = [r for r in roots_idx]
    out = []
    def rec(k, img):
        if k == len(sm): out.append(tuple(img)); return
        for c in cands:
            if all(ip1(R[c], R[img[j]]) == Gs[k][j] for j in range(k)) and ip1(R[c], R[c]) == 2:
                rec(k + 1, img + [c])
    rec(0, [])
    return sm, out

def normaliser(bits):
    res = analyse_clocks(bits, rng, full=False); A = res["_aux"]
    Wm, fv, Rp, W_p, P, phi = A["Wm"], A["fv"], A["Rp"], A["W_p"], A["P"], A["phi"]
    # basis
    ns = sp.Matrix((Wm - I8).tolist()).nullspace()[0]
    den = sp.ilcm(*[sp.Rational(v).q for v in ns]); bv = np.array([int(v * den) for v in ns], dtype=np.int64)
    k = sp.sqrt(sp.Rational(30, ip1(bv, bv))); bv = np.array([int(k * v) for v in bv], dtype=np.int64)
    gam = R[sorted(Rp[2])[0]]
    sm3, im3 = isos(Rp[3], 2); sm5, im5 = isos(Rp[5], 4)
    cols = [bv, gam] + [R[a] for a in sm3] + [R[a] for a in sm5]
    B = np.array(cols, dtype=float).T
    assert abs(np.linalg.det(B)) > 1e-6
    Bi = np.linalg.inv(B)
    Wf = Wm.astype(float)
    found = []
    for sb in (1, -1):
        for sg in (1, -1):
            for i3 in im3:
                for i5 in im5:
                    img = [sb * bv, sg * gam] + [R[a] for a in i3] + [R[a] for a in i5]
                    G = np.array(img, dtype=float).T @ Bi
                    Gr = np.rint(G)
                    if np.abs(G - Gr).max() > 1e-8: continue
                    Gi = Gr.astype(np.int64)
                    # isometry check, and conj to a power of W
                    if not (Gi.T @ CM @ Gi == CM).all(): continue
                    Gin = np.rint(np.linalg.inv(Gi)).astype(np.int64)
                    C = Gi @ Wm @ Gin
                    kk = None
                    for j in range(30):
                        if (C == Wp_list[j]).all(): kk = j; break
                    if kk is not None: found.append((sb, sg, i3, i5, kk, Gi))
    return A, bv, gam, sm3, sm5, found

Wp_list = None
def powers(Wm):
    L = [I8]
    for _ in range(29): L.append(Wm @ L[-1])
    return L

def conj_data(bits, full=True):
    global Wp_list
    res = analyse_clocks(bits, rng, full=False); A = res["_aux"]
    Wp_list = powers(A["Wm"])
    A2, bv, gam, sm3, sm5, found = normaliser(bits)
    kset = Counter(f[4] for f in found)
    return A, bv, gam, found, kset

# ---------- items 1: all 256 orders
dims_all = Counter(); n_N = Counter(); kset_all = Counter(); n_C = Counter(); n_g_by_k = defaultdict(Counter)
ex = {}
for bi, bits in enumerate(BITS):
    A, bv, gam, found, kset = conj_data(bits)
    dims_all[tuple(int(np.trace(A["P"][p]) // 30) for p in (1, 2, 3, 5))] += 1
    n_N[len(found)] += 1
    kset_all[tuple(sorted(kset))] += 1
    n_C[kset.get(1, 0)] += 1
    for kk, c in kset.items(): n_g_by_k[kk][c] += 1
    if bits == LEAN: ex = dict(found=found, bv=bv, gam=gam, A=A)
OUT["dims_over_256"] = {str(k): v for k, v in dims_all.items()}
OUT["normaliser_order_over_256"] = dict(n_N)
OUT["powers_k_realised_over_256"] = {str(k): v for k, v in kset_all.items()}
OUT["centraliser_in_candidates_over_256"] = dict(n_C)
OUT["count_g_per_k"] = {k: dict(v) for k, v in n_g_by_k.items()}
# note: the candidate set is all W(E8)-elements preserving the eigenspaces' roots; its image k set / order is |N(<W>)|; |C| = count with k = 1

# element realising -1 and 17 in the project's order
def describe(f):
    sb, sg, i3, i5, kk, Gi = f
    return dict(k=kk, sign_b=sb, sign_gamma=sg, V3_images=[int(a) for a in i3], V5_images=[int(a) for a in i5])
LEANA = ex["A"]; Wm = LEANA["Wm"]
bv, gam = ex["bv"], ex["gam"]
Wpl = powers(Wm)
def inW(G): return all(tuple(int(v) for v in (G @ R[r])) in RINDEX for r in range(NR))
exk = {}
for f in ex["found"]:
    kk = f[4]
    if kk in (29, 17, 7, 13, 11, 19, 23, 1):
        exk.setdefault(kk, []).append(f)
OUT["lean_order_examples"] = {k: dict(n=len(v), first=describe(v[0])) for k, v in exk.items()}
# exact verification of one element for each k: maps roots to roots and conj
ver = {}
for kk, lst in exk.items():
    Gi = lst[0][5]
    Gin = np.rint(np.linalg.inv(Gi)).astype(np.int64)
    ver[kk] = dict(roots_to_roots=bool(inW(Gi)), conj=bool(((Gi @ Wm @ Gin) == Wpl[kk]).all()), det=int(round(np.linalg.det(Gi))))
OUT["lean_order_verification"] = ver
# the minimal reflection length of the -1 and 17 elements: via number of positive roots sent negative (the Coxeter length) wrt the project's simple system
pos = [r for r in range(NR) if all(c >= 0 for c in R[r])]
def length(Gi): return sum(1 for r in pos if any(c < 0 for c in (Gi @ R[r])))
OUT["lengths_by_k_min_over_found"] = {kk: min(length(f[5]) for f in ex["found"] if f[4] == kk) for kk in sorted({f[4] for f in ex["found"]})}
OUT["k_in_Z30star"] = [k for k in range(30) if np.gcd(k, 30) == 1]

# ---------- item 2: plane of 1 and 2, all 256
plane = Counter(); half = Counter(); roots_in_plane = Counter(); gram = Counter(); latt = Counter()
for bits in BITS:
    res = analyse_clocks(bits, rng, full=False); A = res["_aux"]
    Wm, Rp, P = A["Wm"], A["Rp"], A["P"]
    gm = R[sorted(Rp[2])[0]]
    half[bool((mpow(Wm, 15) == refl_mat(gm)).all())] += 1
    # roots with V3 and V5 components zero
    inpl = [r for r in range(NR) if not (R[r] @ P[3].T).any() and not (R[r] @ P[5].T).any()]
    roots_in_plane[len(inpl)] += 1
    ns = sp.Matrix((Wm - I8).tolist()).nullspace()[0]
    den = sp.ilcm(*[sp.Rational(v).q for v in ns]); bv = np.array([int(v * den) for v in ns], dtype=np.int64)
    k = sp.sqrt(sp.Rational(30, ip1(bv, bv))); bv = np.array([int(k * v) for v in bv], dtype=np.int64)
    plane[(ip1(bv, gm), ip1(bv, bv), ip1(gm, gm))] += 1
    Mb = np.array([bv, gm]).T
    g = 0
    for i in range(8):
        for j in range(i + 1, 8):
            g = math.gcd(g, int(Mb[i, 0] * Mb[j, 1] - Mb[j, 0] * Mb[i, 1]))
    latt[g] += 1       # index of Zb+Zgamma in its saturation = gcd of 2x2 minors
OUT["W15_is_s_gamma_over_256"] = dict(half)
OUT["roots_in_span_b_gamma"] = dict(roots_in_plane)
OUT["gram_b_gamma"] = {str(k): v for k, v in plane.items()}
OUT["index_of_Zb_Zgamma_in_E8_meet_plane"] = {str(k): v for k, v in latt.items()}

# ---------- items 3-4: tick frame labels; tables
tab_counts = Counter(); tab_rows = defaultdict(lambda: defaultdict(Counter)); tab_empty = defaultdict(Counter); tab_ret = defaultdict(Counter)
feel_ok = Counter(); Q_ok = Counter(); Qvec = Counter(); Qtick = Counter(); fixW2 = Counter(); n_orders = 0
subset_by_order = Counter()
for bits in BITS:
    D = build(bits); A = D["A"]; L = labels_of(D)
    Wm = D["Wm"]; phi = A["phi"]; feel = A["feel"]
    Wpl = powers(Wm)
    # fixed space of W^2
    W2 = Wpl[2]; fixW2[8 - sp.Matrix((W2 - I8).tolist()).rank()] += 1
    # b, gamma in the frame: b = sum x_i c_i, gamma = c_3 - c_4 (weak objects slots 3,4)
    cs = D["cs"]; bvec = sum(int(D["x"][i]) * cs[i] for i in range(5)) if False else None
    # Q' check on all roots: Q'(a) = <a, b>/6 + <a, gamma>/2 ; T3' = <a,gamma>/2
    gam = (cs[3] - cs[4]) // 5
    assert ip1(gam, gam) == 2 and tuple(int(v) for v in gam) in RINDEX
    # b via f: <a, b> = f. find b as integer vector: solve CM-pairing: f(r) = ip(R[r], b) -> b = CM^-1 applied? use sympy exact once
    Rm = sp.Matrix(R[:8].tolist())  # placeholder not used
    # b in simple-root coordinates: solve (R @ CM) b = fv in least squares exact
    Msys = sp.Matrix((R @ CM).tolist()); rhs = sp.Matrix([int(v) for v in D["fv"]])
    bsol = (Msys[:8, :]).gauss_jordan_solve(rhs[:8, :])[0] if False else None
    Mx = np.array((R @ CM), dtype=float); bb = np.linalg.lstsq(Mx, D["fv"].astype(float), rcond=None)[0]; bint = np.rint(bb).astype(np.int64)
    assert (R @ CM @ bint == D["fv"]).all() and ip1(bint, bint) == 30
    cosb = F(ip1(bint, bint), 1)
    # Q' as covector vector q = b/6 + gam/2 (rational): norm and angles
    nq = F(ip1(bint, bint), 36) + F(ip1(gam, gam), 4)
    Qvec[(str(nq), str(F(ip1(bint, bint), 36) / nq), str(F(ip1(gam, gam), 4) / nq))] += 1
    # check Q' == <a,q> on all roots, and W-images
    ok_q = True; ok_t = True; ok_2 = True; ok_Y = True
    for l in L:
        a = R[l["r"]]
        q = F(ip1(a, bint), 6) + F(ip1(a, gam), 2)
        if q != l["Q"]: ok_q = False
        a1 = Wm @ a; a2 = Wpl[2] @ a
        q1 = F(ip1(a1, bint), 6) + F(ip1(a1, gam), 2); q2 = F(ip1(a2, bint), 6) + F(ip1(a2, gam), 2)
        if q1 != l["Y"] - l["T3"]: ok_t = False
        if q2 != l["Q"]: ok_2 = False
        if F(ip1(a1, bint), 6) != l["Y"]: ok_Y = False
    Q_ok[(ok_q, ok_t, ok_2, ok_Y)] += 1
    # feel predicates
    kinds = [kind(l) for l in L]; tl = [tlabel(l) for l in L]
    f2 = np.array([bool(feel[2][r]) for r in range(NR)]); f3 = np.array([bool(feel[3][r]) for r in range(NR)]); f5 = np.array([bool(feel[5][r]) for r in range(NR)])
    t3nz = np.array([l["T3"] != 0 for l in L]); colnz = np.array([l["col"] != "1" for l in L]); t5 = np.array([t is not None for t in tl])
    feel_ok[(bool((f2 == t3nz).all()), bool((f3 == colnz).all()), bool((f5 == t5).all()))] += 1
    # table
    for r in range(NR):
        s = "".join(str(p) for p in (2, 3, 5) if feel[p][r]) or "none"
        tab_counts[s] += 1 if bits == LEAN else 0
        subset_by_order[(s, bits)] += 1
        if bits == LEAN: tab_rows[s]["kind"][kinds[r]] += 1
    # empty share and return time per subset: word e_t = phi . W^t a, t=0..29, period
    for r in range(NR):
        s = "".join(str(p) for p in (2, 3, 5) if feel[p][r]) or "none"
        a = R[r]; w = [int(phi @ (Wpl[t] @ a)) for t in range(30)]
        per = next(p for p in (1, 2, 3, 5, 6, 10, 15, 30) if all(w[t] == w[(t + p) % 30] for t in range(30)))
        # share of empty ticks over the period
        ne = sum(1 for t in range(per) if w[t] == 0)
        tab_empty[s][(per, F(ne, per))] += 1
# collect
sub_counts_256 = defaultdict(set)
for (s, bits), c in subset_by_order.items(): sub_counts_256[s].add(c)
OUT["table_counts_all256_sets"] = {s: sorted(v) for s, v in sub_counts_256.items()}
OUT["table_kinds_project_order"] = {s: dict(d["kind"]) for s, d in tab_rows.items()}
OUT["table_return_empty_share_over_256"] = {s: {f"{k[0]}|{k[1]}": v for k, v in d.items()} for s, d in tab_empty.items()}
OUT["feel_matches_labels_(f2=T3!=0, f3=coloured, f5=ringlabel)"] = {str(k): v for k, v in feel_ok.items()}
OUT["Q_vec_norm_cos2b_cos2gamma"] = {str(k): v for k, v in Qvec.items()}
OUT["Q_checks_(Q=<a,q>, Q(Wa)=Y-T3, Q(W2a)=Q, Y(Wa)=Y)"] = {str(k): v for k, v in Q_ok.items()}
OUT["dim_fixed_space_W2"] = dict(fixW2)
import math
OUT["angles"] = dict(cos2_b="5/8", cos2_gamma="3/8", angle_to_b_deg=math.degrees(math.acos(math.sqrt(5 / 8))), angle_to_gamma_deg=math.degrees(math.acos(math.sqrt(3 / 8))), tan2_to_b="3/5")

# per-subset: per root types in the plane etc. frame words for the gamma chi
D = build(LEAN); A = D["A"]; Wpl = powers(D["Wm"]); phi = A["phi"]
gi = RINDEX[tuple(int(v) for v in (D["cs"][3] - D["cs"][4]) // 5)]
OUT["gamma_chi_word"] = [int(phi @ (Wpl[t] @ R[gi])) for t in range(4)]
OUT["minus_gamma_chi_word"] = [int(phi @ (Wpl[t] @ R[NEG[gi]])) for t in range(4)]
# ring of three word (A2 root) and ring of five word (a root of V5)
r3 = sorted(A["Rp"][3])[0]; r5 = sorted(A["Rp"][5])[0]
OUT["A2_root_word"] = [int(phi @ (Wpl[t] @ R[r3])) for t in range(6)]
OUT["A4_root_word_V5"] = [int(phi @ (Wpl[t] @ R[r5])) for t in range(10)]

# ---------- old labels, hub-less turns H (16): Q_old vs H^2
H_list = []
mats = {k: [refl_mat(np.eye(8, dtype=np.int64)[i]) for i in ARMS[k]] for k in PRIMES}
seen = set()
for p5 in itertools.permutations(range(4)):
    M5 = I8.copy()
    for k in p5: M5 = mats[5][k] @ M5
    for p3 in itertools.permutations(range(2)):
        M3 = I8.copy()
        for k in p3: M3 = mats[3][k] @ M3
        H = M5 @ M3 @ mats[2][0]
        key = H.tobytes()
        if key not in seen: seen.add(key); H_list.append(H)
OUT["n_H"] = len(H_list)
Qold = [ip(a, lh.Qv) for a in ROOTS]; Yold = [ip(a, lh.Yv) for a in ROOTS]; T3old = [ip(a, lh.T3v) for a in ROOTS]
hubv = np.array([0, 0, 0, 1, 0, 0, 0, 0])
resH = Counter()
for H in H_list:
    assert (mpow(H, 30) == I8).all()
    H2 = H @ H
    nk_Q = nk_Y = nk_T = nk_h = nk_QY = 0
    for r in range(NR):
        a = R[r]; a2 = H2 @ a; a1 = H @ a
        i2 = RINDEX[tuple(int(v) for v in a2)]; i1 = RINDEX[tuple(int(v) for v in a1)]
        if Qold[i2] == Qold[r]: nk_Q += 1
        if Yold[i2] == Yold[r]: nk_Y += 1
        if T3old[i2] == T3old[r]: nk_T += 1
        if Yold[i1] == Yold[r]: nk_h += 1
    ns = sp.Matrix((H - I8).tolist()).nullspace()[0]
    den = sp.ilcm(*[sp.Rational(v).q for v in ns]); bvh = np.array([int(v * den) for v in ns], dtype=np.int64)
    # is Yold-vector / Qv in span of fixed space of H^2?
    fx2 = sp.Matrix((H2 - I8).tolist()).nullspace()
    Fm = sp.Matrix.hstack(*fx2)
    def in_span(v):
        vv = sp.Matrix([sp.nsimplify(x) for x in v]); return Fm.rank() == sp.Matrix.hstack(Fm, vv).rank()
    resH[(len(fx2), nk_Q, nk_Y, nk_T, nk_h, in_span(lh.Qv), in_span(lh.Yv))] += 1
OUT["oldlabels_H2_(dimfix,Qkept,Ykept,T3kept,Y_after_one_tick,Qv_in_fixspace,Yv_in_fixspace)"] = {str(k): v for k, v in resH.items()}

# ---------- item 4 extra: the subsystem spans
# span(V2,V3): roots in it; span(b,V3); span(V2,V5) etc: count roots with other components zero (fixed order independent? all 256)
span_counts = Counter()
for bits in BITS:
    res = analyse_clocks(bits, rng, full=False); A = res["_aux"]; P = A["P"]
    comp = {p: R @ P[p].T for p in (1, 2, 3, 5)}
    for name, keep in [("V2+V3", (2, 3)), ("b+V3", (1, 3)), ("b+V5", (1, 5)), ("V2+V5", (2, 5)), ("V3+V5", (3, 5)), ("b+V2+V3", (1, 2, 3)), ("b+V2+V5", (1, 2, 5)), ("b+V3+V5", (1, 3, 5)), ("V2+V3+V5", (2, 3, 5))]:
        drop = [p for p in (1, 2, 3, 5) if p not in keep]
        n = sum(1 for r in range(NR) if all(not comp[p][r].any() for p in drop))
        span_counts[(name, n)] += 1
OUT["roots_in_coordinate_subspaces_(name,n):orders"] = {str(k): v for k, v in span_counts.items()}

json.dump(OUT, open(HERE + "/results.json", "w"), indent=1, default=str)
for k, v in OUT.items(): print(k, v)
