#!/usr/bin/env python3
"""Run 1865: do the storeys' own turns (E6, E7, E8 and their hub-less partners) act on the generations?
Reading B: the four copies of the sixteen; reading A: the ten objects of the tick.  Exact integers / Fractions.
Writes only inside sims/run1865.  No Lean."""
import sys, json, collections, itertools, time, random
sys.dont_write_bytecode = True
sys.path.insert(0, '<local-path>')
sys.path.insert(0, '<local-path>')
import numpy as np, sympy as sp
from fractions import Fraction as Fr
from pathlib import Path
from sympy.combinatorics import Permutation, PermutationGroup
import lib_batch9 as ln9
import lib_hinge as lh
D = Path(__file__).resolve().parent
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
T0 = time.time(); random.seed(1865)

R = np.array(ln9.ROOTS, dtype=np.int64); N = 240
C = ln9.C8.astype(np.int64); I8 = np.eye(8, dtype=np.int64)
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R)}
NEG = np.array([IDX[tuple(-int(v) for v in r)] for r in R])
def ip(u, v): return int(np.asarray(u) @ C @ np.asarray(v))
def refl(r): r = np.asarray(r, dtype=np.int64); return I8 - np.outer(r, C @ r)
S = {k: refl(I8[k - 1]) for k in range(1, 9)}
def word(ws, sth):
    M = I8.copy()
    for k in ws: M = (sth if k == 0 else S[k]) @ M
    return M
def perm(M):
    im = (M @ R.T).T
    return np.array([IDX[tuple(int(v) for v in r)] for r in im], dtype=np.int64)
def matof(p): return R[p[[IDX[tuple(int(v) for v in I8[k])] for k in range(8)]]].T      # matrix from a root permutation
def compo(p, q): return p[q]            # p after q
def inv(p): r = np.empty_like(p); r[p] = np.arange(len(p)); return r
def pord(p):
    o = 1; seen = np.zeros(len(p), bool)
    for i in range(len(p)):
        if seen[i]: continue
        c = 0; j = i
        while not seen[j]: seen[j] = True; j = int(p[j]); c += 1
        o = int(np.lcm(o, c))
    return o
def cyc(p, idxs=None):
    idxs = range(len(p)) if idxs is None else idxs
    seen = set(); c = collections.Counter()
    for i in idxs:
        if i in seen: continue
        l = 0; j = i
        while j not in seen: seen.add(j); j = int(p[j]); l += 1
        c[l] += 1
    return dict(sorted(c.items()))
def cps(M):
    co = np.rint(np.poly(M.astype(float))).astype(int)
    x = sp.symbols('x'); return str(sp.factor(sum(int(c) * x ** (8 - i) for i, c in enumerate(co))))
def sg(perms): return PermutationGroup([Permutation([int(v) for v in p]) for p in perms])
def ppow(p, k):
    r = np.arange(len(p))
    for _ in range(k): r = p[r]
    return r

# ---------------------------------------------------------------- the turns inside E8
TH = {8: np.array([2, 3, 4, 6, 5, 4, 3, 2]), 7: np.array([2, 2, 3, 4, 3, 2, 1, 0]), 6: np.array([1, 2, 2, 3, 2, 1, 0, 0])}
for n in (6, 7, 8): assert ip(TH[n], TH[n]) == 2 and tuple(int(v) for v in TH[n]) in IDX
STH = {n: refl(TH[n]) for n in TH}
OUTW = {n: [4, 2, 3, 5, 1] + list(range(6, n + 1)) + [0] for n in (6, 7, 8)}
HUBL = {n: [2, 3, 5, 1] + list(range(6, n + 1)) for n in (6, 7, 8)}
TURN = {}
for n in (6, 7, 8):
    TURN[f"W{n}"] = word(OUTW[n], STH[n]); TURN[f"H{n}"] = word(HUBL[n], STH[n])
assert (TURN["W8"] == ln9.W_MAT.astype(np.int64)).all() and (TURN["H8"] == ln9.H0_MAT.astype(np.int64)).all()
say("E8's W, H agree with lib_batch9 (W_MAT, H0_MAT); E6/E7 turns built from E8's own reflections: nodes 1..n and the reflection in the highest root of E_n (padded with zeros), outward order, as run 1862")
P = {k: perm(M) for k, M in TURN.items()}
ORD = {k: pord(p) for k, p in P.items()}
say("orders:", ORD)

# ---------------------------------------------------------------- labels, copies
lab = [lh.copy_of(tuple(int(v) for v in r)) or 0 for r in ln9.ROOTS]
lab = np.array(lab); MAT = [i for i in range(N) if lab[i] != 0]
assert len(MAT) == 128
CENT = {j: sum(R[i] for i in range(N) if lab[i] == j) for j in (1, 2, 3, 4)}
for j in (1, 2, 3, 4): CENT[-j] = -CENT[j]
# tau_j = a_j + u/2, a_j = centroid/16, u a unit vector in the span with  a_j + a_k + u a root for all pairs (both signs of u tried)
A = {j: [Fr(int(v), 16) for v in CENT[j]] for j in (1, 2, 3, 4)}
def fip(u, v): return sum(Fr(u[i]) * int(C[i, j]) * Fr(v[j]) for i in range(8) for j in range(8) if C[i, j])
UC = []
for r in R:
    u = [Fr(int(r[i])) - A[1][i] - A[2][i] for i in range(8)]
    if fip(u, u) == 1 and all(fip(u, A[j]) == 0 for j in A): UC.append(u)
def tau_set(u): return {j: [A[j][i] + u[i] / 2 for i in range(8)] for j in A}
TAUS = []
for u in UC:
    t = tau_set(u)
    ok = all(fip(t[i], t[j]) == (1 if i == j else 0) for i in t for j in t)
    higgs = all(all((t[i][k] + t[j][k]).denominator == 1 for k in range(8)) and
                tuple(int(t[i][k] + t[j][k]) for k in range(8)) in IDX for i in t for j in t if i < j)
    TAUS.append((u, t, ok, higgs))
say(f"unit vectors u with tau_j = a_j + u/2 orthonormal and tau_j + tau_k a root: {len(UC)} candidates; checks (orthonormal, Higgs sums roots):", [(x[2], x[3]) for x in TAUS])
TAU = [x[1] for x in TAUS if x[2] and x[3]]
RES["n_tau_choices"] = len(TAU)

def copy_map(p):
    """map of labels induced on the 128 matter roots: (is_function, best_count, string)"""
    tg = collections.defaultdict(collections.Counter)
    for i in MAT: tg[int(lab[i])][int(lab[p[i]])] += 1
    func = all(len(c) == 1 and 0 not in c for c in tg.values())
    best = sum(max(c.values()) for c in tg.values())
    tomatter = sum(v for c in tg.values() for t, v in c.items() if t != 0)
    if func:
        s = " ".join(f"{a}>{list(tg[a])[0]}" for a in (1, 2, 3, 4, -1, -2, -3, -4))
    else:
        s = "; ".join(f"{a}>" + ",".join(f"{t}:{v}" for t, v in sorted(tg[a].items())) for a in (1, 2, 3, 4))
    return func, best, tomatter, s
def signed_perm(p):
    """if p maps copies to copies: signed permutation as a tuple of images of +1..+4 (labels), else None"""
    func, best, tm, s = copy_map(p)
    if not func: return None
    return tuple(int(lab[p[next(i for i in MAT if lab[i] == j)]]) for j in (1, 2, 3, 4))
def spmat(sp_):
    M = np.zeros((4, 4), dtype=np.int64)
    for j, t in enumerate(sp_): M[abs(t) - 1, j] = 1 if t > 0 else -1
    return M
def tau_action(M):
    """does the matrix map the tau_j to +-tau_k (for each of the usable u)?  returns list of signed-permutation or None"""
    out = []
    for t in TAU:
        res = []
        for j in (1, 2, 3, 4):
            im = [sum(Fr(int(M[r, c])) * t[j][c] for c in range(8)) for r in range(8)]
            hit = None
            for k in (1, 2, 3, 4):
                if im == t[k]: hit = k
                if im == [-v for v in t[k]]: hit = -k
            res.append(hit)
        out.append(None if None in res else tuple(res))
    return out
def a_action(M):
    """action on the three-dimensional part: g a_j = +-a_k"""
    res = []
    for j in (1, 2, 3, 4):
        im = [sum(Fr(int(M[r, c])) * A[j][c] for c in range(8)) for r in range(8)]
        hit = None
        for k in (1, 2, 3, 4):
            if im == A[k]: hit = k
            if im == [-v for v in A[k]]: hit = -k
        res.append(hit)
    return None if None in res else tuple(res)

# ---------------------------------------------------------------- the family cycle and S_4
S7p, S8p = perm(S[7]), perm(S[8]); STHp = perm(STH[8])
F = compo(S7p, S8p)                     # s_7 s_8 (s_8 applied first), CRY-809
say("\n== 0. family cycle F = s_7 s_8 and the S_4 = <s_7, s_8, s_theta> (s_theta = linear part of the extended node = s_9)")
say("F: order", pord(F), "cycle type on 240", cyc(F), "; fixes", int((F == np.arange(N)).sum()), "roots; on the copies:", copy_map(F)[3], "; signed perm", signed_perm(F))
for nm, pp in (("s7", S7p), ("s8", S8p), ("s_theta", STHp)):
    say(f"  {nm}: on copies {copy_map(pp)[3]}")
S4 = {np.arange(N).tobytes(): np.arange(N)}
fr = [np.arange(N)]
while fr:
    nf = []
    for c in fr:
        for g in (S7p, S8p, STHp):
            t = g[c]
            if t.tobytes() not in S4: S4[t.tobytes()] = t; nf.append(t)
    fr = nf
say("|<s7,s8,s_theta>| =", len(S4), "as permutations of the 240 roots; faithful on the copies:",
    len({signed_perm(p) for p in S4.values()}) == len(S4))
RES["S4_size"] = len(S4)
F_tau = tau_action(matof(F)); F_a = a_action(matof(F))
say("F on the tau_j (u = +-):", F_tau, "; on the a_j (the three-dimensional part):", F_a)

# the stabiliser of the copies (as sets, up to the sign): W(D5) x S_4 x {+-1}
gen_st = [perm(S[k]) for k in (1, 2, 3, 4, 5)] + [S7p, S8p, STHp, NEG.copy()]
GST = {np.arange(N).tobytes(): np.arange(N)}; fr = [np.arange(N)]
while fr:
    nf = []
    for c in fr:
        for g in gen_st:
            t = g[c]; kb = t.tobytes()
            if kb not in GST: GST[kb] = t; nf.append(t)
    fr = nf
GSTa = np.array(list(GST.values()), dtype=np.int16)
say("stabiliser of the copies generated by D5's five reflections, s_7, s_8, s_theta, -1: order", len(GSTa), "(expected 1920 x 24 x 2 = 92160)")
RES["stabiliser_order"] = len(GSTa)
GSTinv = np.argsort(GSTa, axis=1).astype(np.int16)
def class_in_stab(p):
    conj = np.take_along_axis(GSTa, p.astype(np.int16)[GSTinv], axis=1)
    return {r.tobytes() for r in conj.astype(np.int64)}
FCL = class_in_stab(F)
say("class of F in the stabiliser: size", len(FCL))
S4set = set(S4.keys())

# ---------------------------------------------------------------- 1. the turns on the copies
say("\n== 1. every power of W_n, H_n (n = 6, 7, 8): order, fixed roots, cycle type on 240, charpoly, action on the copies, on the tau_j, on the a_j")
ROWS = []
FUNC = {}
for key in ("W6", "H6", "W7", "H7", "W8", "H8"):
    o = ORD[key]
    for k in range(1, o):
        M = np.linalg.matrix_power(TURN[key], k).astype(np.int64); p = ppow(P[key], k); po = o // int(np.gcd(o, k))
        func, best, tm, s = copy_map(p)
        sp_ = signed_perm(p)
        row = dict(elem=f"{key}^{k}", order=po, fixed=int((p == np.arange(N)).sum()), cycles=cyc(p), copies_function=func,
                   copy_best_of_128=best, matter_to_matter_of_128=tm, copy_map=s, tau=tau_action(M), a=a_action(M))
        ROWS.append(row); FUNC[row["elem"]] = (p, M, sp_)
        say(f"{key}^{k:<2} ord {po:<2} fixed {row['fixed']:<3} cyc {row['cycles']}  copies: {'FUNCTION ' if func else 'no, best '}{s if func else str(best)+'/128, to matter '+str(tm)+'/128'}  tau {row['tau']}  a {row['a']}")
RES["rows"] = ROWS
nfunc = [r["elem"] for r in ROWS if r["copies_function"]]
say("elements (powers 1..order-1) that map the four copies to copies:", nfunc)
RES["copies_function"] = nfunc
ntau = [r["elem"] for r in ROWS if any(t is not None for t in r["tau"])]
na = [r["elem"] for r in ROWS if r["a"] is not None]
say("elements that map tau_j to +-tau_k (some choice of u):", ntau, "; that map a_j to +-a_k:", na)
RES["tau_function"] = ntau; RES["a_function"] = na

# the clocks of E7 and E6
say("\n-- the clocks against the family cycle (cycle types on 240, charpoly in R^8, conjugacy)")
CLK = {"W7^4": "clock of three of E7 (W)", "H7^4": "clock of three of E7 (H)", "W6^2": "clock of three of E6 (W)", "H6^2": "clock of three of E6 (H)",
       "W8^10": "clock of three of E8 (W)", "H8^10": "clock of three of E8 (H)", "W7^3": "clock of four of E7 (W)", "H7^3": "clock of four of E7 (H)"}
cpF = cps(matof(F)); say("F: charpoly", cpF, "; cycles", cyc(F))
CONJ = {}
for nm, d in CLK.items():
    p, M, sp_ = FUNC[nm]
    same_cp = cps(M) == cpF
    inS = p.tobytes() in GST; comm = bool((compo(p, F) == compo(F, p)).all()); inclass = p.tobytes() in FCL
    # also conjugate to F^-1 / F in W(E8) at all: same charpoly and cycle type
    CONJ[nm] = dict(order=pord(p), cycles=cyc(p), charpoly=cps(M), same_charpoly_as_F=same_cp, same_cycle_type_as_F=cyc(p) == cyc(F), commutes_F=comm, in_stabiliser=inS, in_class_of_F_in_stabiliser=inclass,
                    in_S4=p.tobytes() in S4set)
    say(f"{nm:6} ({d}): order {pord(p)}, cycles {cyc(p)}, charpoly {cps(M)}; same charpoly as F {same_cp}; same cycle type {cyc(p) == cyc(F)}; commutes with F {comm}; in the stabiliser of the copies {inS}; in the stabiliser-class of F {inclass}; in S_4 {p.tobytes() in S4set}")
RES["clocks_vs_F"] = CONJ
# the stabiliser of the copies: which elements of the E7 / E6 / E8 turn-groups' generated subgroups lie inside?
# does any power of any turn commute with F?
comm_list = [r["elem"] for r in ROWS if (compo(FUNC[r["elem"]][0], F) == compo(F, FUNC[r["elem"]][0])).all()]
say("powers of the six turns that commute with F:", comm_list)
RES["commute_F"] = comm_list
inst = [r["elem"] for r in ROWS if FUNC[r["elem"]][0].tobytes() in GST]
say("powers of the six turns that lie in the stabiliser of the copies (W(D5) x S_4 x {+-1}):", inst)
RES["in_stabiliser"] = inst
ins4 = [r["elem"] for r in ROWS if FUNC[r["elem"]][0].tobytes() in S4set]
say("powers of the six turns that lie in S_4 = <s7,s8,s_theta>:", ins4)

# conjugators: does a conjugate of the E7 clock of three lie in the stabiliser? (class of W7^4 in W(E8)): check that some element of S_4-copies ... skip;
# instead: elements of the stabiliser that are order 3 with the same cycle type as W7^4 / F
o3 = [p for p in GSTa.astype(np.int64) if pord(p) == 3] if False else None

# ---------------------------------------------------------------- 3. groups
say("\n== 3. groups generated")
def enum(gens, cap=6000):
    seen = {np.arange(N).tobytes(): np.arange(N)}; fr = [np.arange(N)]
    while fr and len(seen) < cap:
        nf = []
        for c in fr:
            for g in gens:
                t = g[c]
                if t.tobytes() not in seen: seen[t.tobytes()] = t; nf.append(t)
        fr = nf
    return seen, len(seen) >= cap
def group_report(name, gens):
    gp = sg(gens); order = int(gp.order())
    r = dict(name=name, order=order)
    gfun = [signed_perm(g) for g in gens]
    r["generators_map_copies_to_copies"] = [g is not None for g in gfun]
    if order <= 6000:
        els, capped = enum(gens)
        r["enumerated"] = len(els)
        if all(g is not None for g in gfun):
            imgs = collections.Counter(signed_perm(p) for p in els.values())
            r["image_on_copies"] = len(imgs); r["kernel_on_copies"] = len(els) // len(imgs)
        else:
            nf = sum(1 for p in els.values() if signed_perm(p) is not None)
            r["elements_mapping_copies_to_copies"] = nf
        if order <= 1000:
            cen = [p for p in els.values() if all((compo(p, g) == compo(g, p)).all() for g in gens)]
            r["centre_order"] = len(cen)
            r["element_orders_centre"] = dict(collections.Counter(pord(p) for p in cen))
        r["element_orders"] = dict(sorted(collections.Counter(pord(p) for p in els.values()).items()))
        r["S4_intersection"] = len(set(els) & S4set)
        r["stabiliser_intersection"] = len(set(els) & set(GST))
    say(json.dumps(r, default=str))
    return r, gp
G = {}
r, gp = group_report("<W7^3, H7^3> (clocks of four, E7)", [FUNC["W7^3"][0], FUNC["H7^3"][0]]); G["96"] = r
r, gp96 = r, gp
r, _ = group_report("<W7^4, W7^3> (clocks of three and four of one E7 turn)", [FUNC["W7^4"][0], FUNC["W7^3"][0]]); G["W7"] = r
r, _ = group_report("<W7^4, F>", [FUNC["W7^4"][0], F]); G["W74F"] = r
r, _ = group_report("<W7^3, F>", [FUNC["W7^3"][0], F]); G["W73F"] = r
r, _ = group_report("<W7^4, W7^3, F>", [FUNC["W7^4"][0], FUNC["W7^3"][0], F]); G["W7clocks_F"] = r
r, _ = group_report("<W6^2, F>", [FUNC["W6^2"][0], F]); G["W62F"] = r
r, _ = group_report("<W6^2, H6^2> (SL(2,3))", [FUNC["W6^2"][0], FUNC["H6^2"][0]]); G["24"] = r
r, _ = group_report("<W6, W7, W8> (nested turns)", [P["W6"], P["W7"], P["W8"]]); G["nested"] = r
r, _ = group_report("<W6, W7>", [P["W6"], P["W7"]]); G["W6W7"] = r
r, _ = group_report("<W7, W8>", [P["W7"], P["W8"]]); G["W7W8"] = r
r, _ = group_report("<W7^3, H7^3, F>", [FUNC["W7^3"][0], FUNC["H7^3"][0], F]); G["96F"] = r
RES["groups"] = G

# the centre of the order-96 group
say("\n-- the centre of <W7^3, H7^3>")
els96, _ = enum([FUNC["W7^3"][0], FUNC["H7^3"][0]])
gens96 = [FUNC["W7^3"][0], FUNC["H7^3"][0]]
cen = [p for p in els96.values() if all((compo(p, g) == compo(g, p)).all() for g in gens96)]
z = [p for p in cen if pord(p) == 4][0]
Mz = matof(z)
say("centre order", len(cen), "orders", dict(collections.Counter(pord(p) for p in cen)), "; generator z: order", pord(z), "charpoly in R^8", cps(Mz), "; fixed roots", int((z == np.arange(N)).sum()), "; cycles", cyc(z))
z2 = compo(z, z)
say("z^2: charpoly", cps(matof(z2)), "; fixed roots", int((z2 == np.arange(N)).sum()), "; z^2 acts as -1 on roots outside its fixed space:", cyc(z2))
fixmat = [i for i in MAT if z[i] == i]
say("z on the 128 matter roots: fixed", len(fixmat), "; maps matter to matter:", sum(1 for i in MAT if lab[z[i]] != 0), "; cycles on matter (where it stays in matter):", cyc(z, MAT))
say("z on the copies (function?)", copy_map(z)[3], "; z on the tau_j:", tau_action(Mz), "; on the a_j:", a_action(Mz))
RES["z"] = dict(order=pord(z), charpoly=cps(Mz), fixed=int((z == np.arange(N)).sum()), fixed_matter=len(fixmat), cycles=cyc(z))
# kinds in both readings
KA = [l["kind"] for l in ln9.RA["labels"]]; KB = [(l["cls"], l["name"], l["copy"]) for l in ln9.RB["labels"]]
BL = [l["BL"] for l in ln9.RB["labels"]]; YA = [l["Y"] for l in ln9.RA["labels"]]
def kind_table(pp, kinds, tag):
    t = collections.defaultdict(collections.Counter)
    for i in range(N): t[kinds[i]][kinds[pp[i]]] += 1
    say(f"   {tag}: kind -> kinds of the images (and fixed roots):")
    for k, c in sorted(t.items(), key=lambda kv: str(kv[0])):
        fx = sum(1 for i in range(N) if kinds[i] == k and pp[i] == i)
        say(f"     {str(k):28} {dict((str(a), b) for a, b in c.items())} fixed {fx}")
    return {str(k): {str(a): b for a, b in c.items()} for k, c in t.items()}
KB2 = [(b[0], b[1]) for b in KB]
say("reading A (tick-frame kinds):"); RES["z_kinds_A"] = kind_table(z, KA, "A")
say("reading B (old labels, class and name):"); RES["z_kinds_B"] = kind_table(z, KB2, "B")
dBL = collections.Counter(str(BL[z[i]] - BL[i]) for i in MAT if lab[z[i]] != 0)
say("change of B - L (old labels) over matter roots that stay matter:", dict(dBL), "; B-L mod 4 / hand not a root-permutation property: z has no eigenvalue on roots, only on R^8")

# ---------------------------------------------------------------- 4. eigen-decompositions of the candidates
say("\n== 4. eigenspaces on the span of the copies for the candidates that act (the signed permutation of the four, on the tau_j basis)")
def eig_report(name, sp_):
    M = spmat(sp_); ev = np.linalg.eigvals(M.astype(float))
    spm = sp.Matrix(M.tolist()); out = []
    for val, mult, vecs in spm.eigenvects():
        out.append((str(sp.nsimplify(val)), int(mult), [list(v) for v in vecs]))
    say(f"  {name}: signed perm {sp_}; eigenvalues", sorted(np.round(ev, 6), key=lambda v: (v.real, v.imag)), "; eigenvectors in the tau basis:", out)
    return out
cand = {"F=s7s8": signed_perm(F), "s7": signed_perm(S7p), "s8": signed_perm(S8p), "s_theta": signed_perm(STHp),
        "s7 s8 s_theta (4-cycle, Coxeter of A3)": signed_perm(compo(compo(S7p, S8p), STHp)),
        "(s7)(s_theta) (two swaps)": signed_perm(compo(S7p, STHp))}
RES["eig"] = {}
for nm, s_ in cand.items():
    if s_ is not None: RES["eig"][nm] = eig_report(nm, s_)
# for each four-cycle: the minus-one eigenvector (1,-1,1,-1) in the cycle order, against tau_4, u, the sum
sumt = np.ones(4)
say("  for a four-cycle on the labels (a b c d) the -1 eigenvector is (+,-,+,-) on the four in cycle order; against tau_4 (e_4) its cosine is +-1/2, and against u = (1/2)(tau_1+..+tau_4) it is 0: the 'apart' vector of a four-cycle is orthogonal to u and not tau_4. The invariant one is u (cos with u = 1).")
say("  for the three-cycle F fixing the fourth: eigenvalues 1, 1, w, w^2: the invariant plane is spanned by tau_4 and u (equivalently tau_4 and tau_1+tau_2+tau_3); the 'apart' vector is the fixed tau_4 itself, orthogonal to the three-plane of w, w^2.")

# ---------------------------------------------------------------- 2. reading A
say("\n== 2. reading A: the ten objects (five turning: yp; five still: y) -- does the element permute them (g c = +-c')?")
YPm = np.array([[int(5 * v) for v in l["yp"]] for l in ln9.RA["labels"]]); Ym = np.array([[int(5 * v) for v in l["y"]] for l in ln9.RA["labels"]])
def obj_action(p, X):
    Xp = X[p]          # readings at g(alpha): <g alpha, c_b>
    res = {}
    for s in (1, -1):
        mp = {}
        for a in range(5):
            for b in range(5):
                if (Xp[:, b] == s * X[:, a]).all(): mp[a] = b
        res[s] = mp
    return res
pW = P["W8"]; wc = obj_action(pW, YPm)[1]; say("W on the turning objects:", wc, " (5-cycle):", cyc(np.array([wc[a] for a in range(5)])))
ringorder = [0]
while len(ringorder) < 5: ringorder.append(wc[ringorder[-1]])
say("ring of five (order along W):", ringorder, "; objects u_m = ringorder[m]")
pos = {a: m for m, a in enumerate(ringorder)}
wcs = obj_action(pW, Ym)[1]; say("W on the still objects:", wcs)
A_ROWS = []
for key in ("W6", "H6", "W7", "H7", "W8", "H8"):
    for k in range(1, ORD[key]):
        p = FUNC[f"{key}^{k}"][0]
        ta = obj_action(p, YPm); sa = obj_action(p, Ym)
        full_t = {s: m for s, m in ta.items() if len(m) == 5}; full_s = {s: m for s, m in sa.items() if len(m) == 5}
        nt = max(len(m) for m in ta.values()); ns = max(len(m) for m in sa.values())
        row = dict(elem=f"{key}^{k}", turning_mapped=nt, still_mapped=ns)
        if full_t:
            s, m = next(iter(full_t.items())); pm = [pos[m[ringorder[q]]] for q in range(5)]     # permutation of ring places
            fixed = [q for q in range(5) if pm[q] == q]; adj = any((a_ - b_) % 5 in (1, 4) for a_ in fixed for b_ in fixed if a_ != b_)
            row["turning_perm_on_ring_places"] = pm; row["turning_sign"] = s
            row["fix_adjacent_pair_cycle_rest"] = bool(len(fixed) == 2 and adj and sorted(cyc(np.array(pm)).items()) == [(1, 2), (3, 1)])
            row["four_cycle_fix_one"] = sorted(cyc(np.array(pm)).items()) == [(1, 1), (4, 1)]
        if full_s:
            s, m = next(iter(full_s.items())); row["still_perm"] = [m[a] for a in range(5)]; row["still_sign"] = s
        A_ROWS.append(row)
        if nt or ns:
            say(f"{key}^{k:<2} turning objects mapped to objects: {nt}/5, still: {ns}/5", {k_: v for k_, v in row.items() if k_ in ("turning_perm_on_ring_places", "still_perm", "fix_adjacent_pair_cycle_rest", "four_cycle_fix_one")})
act = [r["elem"] for r in A_ROWS if r["turning_mapped"] == 5 or r["still_mapped"] == 5]
say("elements that permute all five turning or all five still objects:", act)
RES["reading_A_elements_acting"] = act
RES["reading_A_rows"] = A_ROWS
part = [(r["elem"], r["turning_mapped"], r["still_mapped"]) for r in A_ROWS if (0 < r["turning_mapped"] < 5) or (0 < r["still_mapped"] < 5)]
say("elements that map only some objects to objects (turning, still):", part)
mx = max([r["turning_mapped"] for r in A_ROWS if r["elem"] not in [f"W8^{k}" for k in range(1, 30)]] + [0])
say("largest number of turning objects mapped to objects by an E6/E7 element or hub-less one:", mx)
# the family cycle and S_4 elements on the ten objects
for nm, pp in (("F", F), ("s7", S7p), ("s8", S8p), ("s_theta", STHp)):
    ta = obj_action(pp, YPm); sa = obj_action(pp, Ym)
    say(f"  {nm} on the turning objects: {[ (s, m) for s, m in ta.items() if m ]}  still: {[ (s, m) for s, m in sa.items() if m ]}")
RES["reading_A_family"] = {nm: [obj_action(pp, YPm), obj_action(pp, Ym)] for nm, pp in (("F", F), ("s7", S7p), ("s8", S8p), ("s_theta", STHp))}

# ---------------------------------------------------------------- 5. rings of three and bit patterns
say("\n== 5. rings of three of the clocks of three: pattern of <alpha, closing root> over the ring; (1,0,-1) means shares (alpha, omega) = (1/3, 2/3)")
CLOSE = {"theta": TH[8], "gamma": np.array([1, 2, 2, 3, 2, 2, 1, 1]), "alpha2": I8[1], "alpha8": I8[7], "theta7": TH[7], "theta6": TH[6]}
for k, v in CLOSE.items(): assert tuple(int(t) for t in v) in IDX, k
# clocks of three (order 3 only): E6, E7, E8 (both W and H), plus F
CL3 = {"F": F}
for nm in ("W6^2", "H6^2", "W7^4", "H7^4", "W8^10", "H8^10", "W8^20", "H8^20", "W6^4", "H6^4", "W7^8", "H7^8"):
    CL3[nm] = FUNC[nm][0]
def rings3(p):
    seen = set(); out = []
    for i in range(N):
        if i in seen: continue
        c = [i, int(p[i]), int(p[p[i]])]
        if len(set(c)) == 3 and int(p[c[2]]) == i: out.append(tuple(c)); seen |= set(c)
        else: seen.add(i)
    return out
def is_triangle(ring):
    ls = [int(lab[i]) for i in ring]
    return all(l != 0 for l in ls) and len({abs(l) for l in ls}) == 3 and 4 not in {abs(l) for l in ls} and len({l > 0 for l in ls}) == 1
T5 = {}
for nm, p in CL3.items():
    rg = rings3(p); T5[nm] = {}
    for cn, cv in CLOSE.items():
        pats = collections.Counter(tuple(sorted(ip(R[i], cv) for i in ring)) for ring in rg)
        nb = [ring for ring in rg if tuple(sorted(ip(R[i], cv) for i in ring)) == (-1, 0, 1)]
        ntri = sum(1 for ring in nb if is_triangle(ring)); nT = sum(1 for ring in rg if is_triangle(ring))
        T5[nm][cn] = dict(rings=len(rg), pattern_1_0_m1=len(nb), of_these_triangles_of_copies_123=ntri, all_copy_triangles=nT, patterns={str(k): v for k, v in pats.items()})
    say(f"{nm}: {len(rg)} rings of three; copy triangles (one root from each of copies 1,2,3, one sign): {nT}")
    for cn in CLOSE:
        d = T5[nm][cn]; say(f"   closing root {cn:7}: pattern (1,0,-1) on {d['pattern_1_0_m1']} rings (triangles among them: {d['of_these_triangles_of_copies_123']}); patterns {d['patterns']}")
RES["rings3"] = T5
# the triangle of the three alike: F's rings on matter: shares with theta etc already above; triangle count
say("triangles of the three alike copies = F's matter rings (copies 1,2,3 with the same sign):", len([r for r in rings3(F) if is_triangle(r)]), "(expected 16 + 16 = 32 = 16 sixteen-members x 2 signs)")
# any ring of any other clock of three that is also an F ring?
Fr_ = {frozenset(r) for r in rings3(F)}
for nm, p in CL3.items():
    if nm == "F": continue
    sh = sum(1 for r in rings3(p) if frozenset(r) in Fr_)
    say(f"   rings of {nm} that are also rings of F (as sets): {sh}")
    RES.setdefault("shared_rings_with_F", {})[nm] = sh

# ---------------------------------------------------------------- extras
say("\n== 6. extras: what the small clocks are")
def refl_root(p):
    for i in range(N):
        if (perm(refl(R[i])) == p).all(): return i
for nm in ("W6^3", "H6^3", "W8^15", "H8^15"):
    i = refl_root(FUNC[nm][0])
    if i is None: say(nm, "is not a reflection"); continue
    say(f"{nm} is the reflection in the root {tuple(int(v) for v in R[i])}: reading A kind {KA[i]}, reading B {KB2[i]}, copy label {int(lab[i])}; <root, theta> = {ip(R[i], TH[8])}")
# the clocks of three as elements of the Weyl groups of the turning / still A4 and of the colour
turn_roots = [i for i in range(N) if all(YPm[i, a] == 0 for a in range(5)) is False and sum(abs(v) for v in YPm[i]) == 10 and sum(abs(v) for v in Ym[i]) == 0]
say("roots seen only by the turning objects (turning A4):", len(turn_roots))
for nm in ("W7^4", "W6^3"):
    p = FUNC[nm][0]; moved = [i for i in range(N) if p[i] != i]
    say(f"{nm}: moves {len(moved)} roots; all moved roots have a turning reading (not purely still): {all(sum(abs(v) for v in YPm[i]) > 0 for i in moved)}; fixes every still object pointwise: {all((Ym[p[i]] == Ym[i]).all() for i in range(N))}; permutes the 20 turning roots as: {cyc(p, turn_roots)}")
# the A5 <W7^4, F>
els, _ = enum([FUNC["W7^4"][0], F]); o5 = [p for p in els.values() if pord(p) == 5]
say("<W7^4, F> (order 60): element of order 5: cycles", cyc(o5[0]), "charpoly", cps(matof(o5[0])), "; against W8^6 (clock of five):", cyc(FUNC["W8^6"][0]), cps(FUNC["W8^6"][1]))
say("   the order-5 elements that equal a power of W8, W8's conjugates not tested; order-3 elements of the A5 and F: cycles", cyc([p for p in els.values() if pord(p) == 3][0]))
S5ct = set(compo(compo(a, b), inv(a)).tobytes() for a in els.values() for b in [F])
say("   the 60 elements as permutations of the 240 roots; the A5 acts on the five turning objects? (mapped counts)", sorted(collections.Counter((len(obj_action(p, YPm)[1]), len(obj_action(p, YPm)[-1])) for p in els.values()).items()))
# z's fixed roots against the D4 of the copies
fixz = {i for i in range(N) if z[i] == i}
RES["z_fixed_roots"] = len(fixz)
def in_span_copies(i):
    r = [Fr(int(v)) for v in R[i]]
    # r in span(tau) <=> r orthogonal to the complement; test: r equals sum <r,tau_j> tau_j (tau orthonormal)
    if not TAU: return None
    t = TAU[0]; rec = [sum(fip(r, t[j]) * t[j][k] for j in t) for k in range(8)]
    return rec == r
D4c = {i for i in range(N) if in_span_copies(i)}
say("roots in the span of the tau_j (the copies' D4):", len(D4c), "; z's fixed roots:", len(fixz), "; equal:", D4c == fixz, "; overlap:", len(D4c & fixz), "; D4 of the copies fixed pointwise by z^2:", all(compo(z, z)[i] == i for i in D4c), "; z acts on D4c as", cyc(z, sorted(D4c)))
mz = [i for i in range(N) if z[z[i]] == NEG[i]]
say("roots with z^2 alpha = -alpha:", len(mz), "; these against D4c:", len(set(mz) & D4c))
RES["D4c"] = len(D4c)
res_u = []
for ui, t in enumerate(TAU):
    D4u = set()
    for i in range(N):
        r = [Fr(int(v)) for v in R[i]]
        if [sum(fip(r, t[j]) * t[j][k] for j in t) for k in range(8)] == r: D4u.add(i)
    res_u.append((len(D4u), D4u == fixz, len(D4u & fixz), len(D4u & set(mz)), tau_action(matof(z))[ui] if False else None))
say("for each of the", len(TAU), "choices of u (the u of the five D5 directions, both signs): (roots in the tau span, equals z's fixed roots, overlap with them, overlap with roots z^2 flips):", res_u)
RES["D4_by_u"] = res_u

json.dump(RES, open(D / "results.json", "w"), indent=1, default=lambda o: int(o) if isinstance(o, (np.integer,)) else (o.tolist() if isinstance(o, np.ndarray) else str(o)))
open(D / "out.txt", "w").write("\n".join(OUT) + "\n")
say(f"done in {time.time() - T0:.1f}s")
