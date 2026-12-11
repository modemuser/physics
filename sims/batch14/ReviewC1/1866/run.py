#!/usr/bin/env python3
"""Run 1866: generations as the three places cycled by E7's clock of three? Fixed pair against the anomaly-free U(1)'s marked pair.
Exact (integers, Fractions). Writes only inside sims/run1866. No Lean, no git."""
import sys, json, collections, itertools, time, io, re, contextlib
sys.dont_write_bytecode = True
sys.path.insert(0, '<local-path>'); sys.path.insert(0, '<local-path>')
import numpy as np
from fractions import Fraction as Fr
from pathlib import Path
from sympy.combinatorics import Permutation, PermutationGroup
import lib_batch9 as ln9, lib_hinge as lh
D = Path(__file__).resolve().parent
ROOT = "<local-path>"
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
T0 = time.time()
R = np.array(ln9.ROOTS, dtype=np.int64); N = 240
C = ln9.C8.astype(np.int64); I8 = np.eye(8, dtype=np.int64)
PR = R @ C @ R.T
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R)}
NEG = np.array([IDX[tuple(-int(v) for v in r)] for r in R])
def ip(u, v): return int(np.asarray(u) @ C @ np.asarray(v))
def fip(u, v): return sum(Fr(u[i]) * int(C[i, j]) * Fr(v[j]) for i in range(8) for j in range(8) if C[i, j])
def refl(r): r = np.asarray(r, dtype=np.int64); return I8 - np.outer(r, C @ r)
S = {k: refl(I8[k - 1]) for k in range(1, 9)}
def perm(M):
    return np.array([IDX[tuple(int(v) for v in (M @ r))] for r in R], dtype=np.int64)
def compo(p, q): return p[q]
def pord(p):
    o = 1; seen = np.zeros(len(p), bool)
    for i in range(len(p)):
        if seen[i]: continue
        c = 0; j = i
        while not seen[j]: seen[j] = True; j = int(p[j]); c += 1
        o = int(np.lcm(o, c))
    return o
def cyc(p):
    seen = set(); c = collections.Counter()
    for i in range(len(p)):
        if i in seen: continue
        l = 0; j = i
        while j not in seen: seen.add(j); j = int(p[j]); l += 1
        c[l] += 1
    return dict(sorted(c.items()))
def mpow(M, k):
    o = I8.copy()
    for _ in range(k): o = M @ o
    return o
def inv_int(M): return np.rint(np.linalg.inv(M.astype(float))).astype(np.int64)

# ------------------------------------------------ turns W_n, H_n as in run 1865
TH = {8: np.array([2, 3, 4, 6, 5, 4, 3, 2]), 7: np.array([2, 2, 3, 4, 3, 2, 1, 0]), 6: np.array([1, 2, 2, 3, 2, 1, 0, 0])}
STH = {n: refl(TH[n]) for n in TH}
def word(ws, sth):
    M = I8.copy()
    for k in ws: M = (sth if k == 0 else S[k]) @ M
    return M
OUTW = {n: [4, 2, 3, 5, 1] + list(range(6, n + 1)) + [0] for n in (6, 7, 8)}
HUBL = {n: [2, 3, 5, 1] + list(range(6, n + 1)) for n in (6, 7, 8)}
TURN = {}
for n in (6, 7, 8):
    TURN[f"W{n}"] = word(OUTW[n], STH[n]); TURN[f"H{n}"] = word(HUBL[n], STH[n])
W = ln9.W_MAT.astype(np.int64); H = ln9.H0_MAT.astype(np.int64)
assert (TURN["W8"] == W).all() and (TURN["H8"] == H).all()
def P_of(M): return perm(M)
W74 = mpow(TURN["W7"], 4); H74 = mpow(TURN["H7"], 4); W63 = mpow(TURN["W6"], 3); W62 = mpow(TURN["W6"], 2); H62 = mpow(TURN["H6"], 2)
S7p, S8p, STHp = perm(S[7]), perm(S[8]), perm(STH[8]); F = compo(S7p, S8p)
Fm = S[7] @ S[8]     # s_7 s_8 (s_8 first), as run 1865

# ------------------------------------------------ g0 (the 40-reflection word, as batch12)
src37 = open(ROOT + "/sims/run1837/run.py").read(); ns37 = {"__name__": "r37", "__file__": ROOT + "/sims/run1837/run.py"}
with contextlib.redirect_stdout(io.StringIO()): exec(src37.split("# order and spectrum")[0], ns37)
Sm = [np.rint(m).astype(np.int64) for m in ns37["Sm"]]
txt = open(ROOT + "/Physics/Attach/Batch10/HubLessConjugateToTick.lean").read()
wordG = [int(x) for x in re.search(r'def wordG : List \(Fin 8\) :=\s*\[(.*?)\]', txt, re.S).group(1).replace('\n', ' ').split(',')]
g0 = I8.copy()
for i in wordG: g0 = g0 @ Sm[i]
g0i = inv_int(g0); assert (g0 @ W @ g0i == H).all()

# ------------------------------------------------ objects, labels (reading A)
LA = ln9.RA["labels"]; cT = [tuple(x) for x in ln9.RA['c_turn']]; cS = [tuple(x) for x in ln9.RA['c_still']]
YAv = tuple(ln9.RA['Yv'])
assert all(fip(R[i], YAv) == LA[i]['Y'] for i in range(N)), "Y_A = <alpha, Yv>"
KIND = [l['kind'] for l in LA]
yp_ok = all(fip(R[i], cT[a]) == LA[i]['yp'][a] for i in range(N) for a in range(5))
say("check: yp reading of every root = <alpha, cT[a]> (cT index = yp index):", yp_ok)
def mv(M, v): return tuple(sum(Fr(int(M[r, c])) * v[c] for c in range(8)) for r in range(8))
Wc = [cT.index(mv(W, cT[a])) if mv(W, cT[a]) in cT else None for a in range(5)]
say("W on cT[a]:", Wc, "(ring order = cT index iff cT[a] -> cT[a+1])")
assert Wc == [1, 2, 3, 4, 0]

def rootvec_int(v):
    if any(Fr(x).denominator != 1 for x in v): return None
    return IDX.get(tuple(int(x) for x in v))
def ring_roots(vecs):
    d = {}
    for a in range(5):
        for b in range(5):
            if a != b:
                i = rootvec_int(tuple(x - y for x, y in zip(vecs[a], vecs[b])))
                if i is None: return None
                d[(a, b)] = i
    return d
def ring_action(p, rr):
    """permutation pi of the five places with p(r_ab) = r_{pi a, pi b} (sign +), or sign - (p = -sigma); None if p does not permute the A4"""
    inv = {v: k for k, v in rr.items()}
    for sgn in (1, -1):
        q = p if sgn == 1 else NEG[p]
        cand = {}
        ok = True
        for a in range(5):
            sets = [set(inv.get(int(q[rr[(a, b)]]), (None, None))) for b in range(5) if b != a]
            common = set.intersection(*sets) - {None}
            if len(common) != 1: ok = False; break
            cand[a] = next(iter(common))
        if ok and sorted(cand.values()) == list(range(5)) and all(int(q[rr[(a, b)]]) == rr[(cand[a], cand[b])] for a in range(5) for b in range(5) if a != b):
            return tuple(cand[a] for a in range(5)), sgn
    return None
RRW = ring_roots(cT); assert RRW is not None
def cyc_str(pi):
    seen = set(); out = []
    for a in range(5):
        if a in seen: continue
        c = [a]; seen.add(a); j = pi[a]
        while j != a: c.append(j); seen.add(j); j = pi[j]
        if len(c) > 1: out.append("(" + " ".join(map(str, c)) + ")")
    return "".join(out) or "id"
def shape(pi):
    fixed = tuple(a for a in range(5) if pi[a] == a); moved = tuple(a for a in range(5) if pi[a] != a)
    return fixed, moved

say("\n== 0. W's own ring (cT numbering = ring order); the storeys' clocks on it")
for nm, M in (("W6^3", W63), ("W6^2", W62), ("W7^4", W74), ("W8", W), ("W8^10", mpow(W, 10)), ("W8^15=s_gamma", mpow(W, 15)), ("H7^4", H74), ("H6^2", H62), ("F=s7s8", Fm)):
    r = ring_action(perm(M), RRW)
    say(f"  {nm:14} on W's ring places: {None if r is None else (cyc_str(r[0]), 'sign %+d' % r[1])}")
RES['W_ring'] = {nm: (lambda r: None if r is None else [cyc_str(r[0]), r[1]])(ring_action(perm(M), RRW)) for nm, M in (("W6^3", W63), ("W6^2", W62), ("W7^4", W74), ("W8", W), ("H7^4", H74), ("F", Fm))}
pi74 = ring_action(perm(W74), RRW)[0]; FIX74, MOV74 = shape(pi74)
say("W7^4: cycled triple", MOV74, "fixed pair", FIX74)
RES['W74'] = dict(pi=cyc_str(pi74), fixed=FIX74, cycled=MOV74)
# fixed roots of W7^4: which E7s contain it
fx = [i for i in range(N) if perm(W74)[i] == i]
th_i = IDX[tuple(int(v) for v in TH[8])]
gam_i = [i for i in range(N) if (W @ R[i] == -R[i]).all()][0]
say("W7^4 fixes", len(fx), "roots; fixes theta:", th_i in fx, "; fixes gamma:", gam_i in fx, "(so it lies in W(E7 of theta) and W(E7 of gamma), both with this 3-cycle)")
RES['W74_fixes_theta_and_gamma'] = [th_i in fx, gam_i in fx]

# ------------------------------------------------ 1. the marking
say("\n== 1. the marked pair of every conjugator g' = g0 s W^k (s = +-1, k = 0..29)")
M_B = [i for i in range(N) if (ln9.RB['labels'][i]['copy'] or 0) > 0]; assert len(M_B) == 64
def chain(Sx):
    Sx = sorted(Sx); a = Sx[0]; b = [x for x in Sx if PR[a, x] == -1][0]; return a, b
def clockset(M, n):
    Pm = sum(mpow(M, k) for k in range(n)); return [i for i in range(N) if not (Pm @ R[i]).any()]
CA = clockset(W, 3); a_c, b_c = chain(CA)
def anom(Yv, S_, wts=None, sw=gam_i):
    tot = dict(su3_3=Fr(0), su3_2_u1=Fr(0), su2_2_u1=Fr(0), u1_3=Fr(0), grav=Fr(0), w=Fr(0))
    for n_, s in enumerate(S_):
        wt = Fr(1) if wts is None else Fr(wts[n_])
        x = int(PR[s, a_c]) + 2 * int(PR[s, b_c]); y = fip(R[s], Yv); t = int(PR[s, sw])
        tot['su3_3'] += wt * Fr(x ** 3, -6); tot['su3_2_u1'] += wt * y * Fr(x * x, 6); tot['su2_2_u1'] += wt * y * Fr(t * t, 2)
        tot['u1_3'] += wt * y ** 3; tot['grav'] += wt * y; tot['w'] += wt * Fr(t * t, 2)
    tot['witten_odd'] = (int(tot['w']) % 2) if tot['w'].denominator == 1 else 'frac'
    del tot['w']; return tot
def free(a): return all(v == 0 for k, v in a.items() if k != 'witten_odd') and a['witten_odd'] == 0
def Ym(m, sgn=-1): return tuple(YAv[j] / 5 + sgn * cT[m][j] for j in range(8))
MARK = {}
SPEC = {}
for s in (1, -1):
    for k in range(30):
        c = s * mpow(W, k); gp = g0 @ c; gpi = inv_int(gp)
        gMB = [IDX[tuple(int(z) for z in (gpi @ R[i]))] for i in M_B]
        hits = [m for m in range(5) if free(anom(Ym(m), gMB))]
        MARK[(s, k)] = (tuple(hits), gp, gMB)
dist = collections.Counter(h[0] for h in MARK.values())
say("pairs marked over the 60 conjugators:", dict(dist))
RES['marked_pairs'] = {str(k): v for k, v in dist.items()}
def pair_of(s, k): return MARK[(s, k)][0]
say("g0 itself (s=+1, k=0): marked", pair_of(1, 0))
# the k-dependence
kdep = {k: pair_of(1, k) for k in range(30)}
say("s=+1: k -> pair", kdep); say("s=-1: k -> pair", {k: pair_of(-1, k) for k in range(30)})
RES['kdep_plus'] = {str(k): v for k, v in kdep.items()}; RES['kdep_minus'] = {str(k): v for k, v in {k: pair_of(-1, k) for k in range(30)}.items()}
# Delta_5^3
a6 = mpow(W, 6); b6 = mpow(H, 6); D5 = a6 @ b6 @ a6; D53 = mpow(D5, 3)
say("Delta_5 = W^6 H^6 W^6: order", pord(perm(D5)), "; Delta_5^3 W Delta_5^-3 = H:", bool((D53 @ W @ inv_int(D53) == H).all()), "; Delta_5^3 = g0 W^24:", bool((D53 == g0 @ mpow(W, 24)).all()))
ck = [(s, k) for s in (1, -1) for k in range(30) if (MARK[(s, k)][1] == D53).all()]
say("Delta_5^3 as (s, k):", ck, " marked pair:", [pair_of(*x) for x in ck])
RES['Delta53'] = dict(sk=ck, pair=[pair_of(*x) for x in ck])
# Which conjugators mark the fixed pair of W7^4 ({3,4}) ?
target = tuple(sorted(FIX74))
good = [(s, k) for (s, k), v in MARK.items() if tuple(sorted(v[0])) == target]
say("conjugators marking the fixed pair", target, ":", len(good), good)
RES['fixed_pair_conjugators'] = good
# properties of each conjugator
W74p = perm(W74); H74p = perm(H74)
H7 = perm(TURN["H7"])
props = []
for (s, k), (hits, gp, gMB) in MARK.items():
    gpp = perm(gp); gpi = inv_int(gp)
    conjW74 = (gp @ W74 @ gpi)
    comm = bool((gp @ W74 == W74 @ gp).all())
    eqH74 = bool((conjW74 == H74).all()); eqH74i = bool((conjW74 == inv_int(H74)).all())
    # invariance of the marking charges under W7^4 (is the marked object fixed by the generation cycle?)
    invs = {m: tuple(mv(W74, Ym(m))) == Ym(m) for m in range(5)}
    props.append(dict(s=s, k=k, pair=hits, commutes_W74=comm, conj_W74_is_H74=eqH74, conj_W74_is_H74_inv=eqH74i, marking_charges_W74_invariant=[m for m in hits if invs[m]], is_Delta53=bool((gp == D53).all())))
RES['conjugator_props'] = props
say("conjugators that commute with W7^4:", sum(p['commutes_W74'] for p in props), "; that carry W7^4 to H7^4 or its inverse:", sum(p['conj_W74_is_H74'] or p['conj_W74_is_H74_inv'] for p in props))
say("marked pair vs W7^4: Y_A/5 - cT_m is W7^4-invariant iff m is a fixed place; for each distinct marked pair: invariance of its two charges ->",
    {str(p0): [p for p in props if p['pair'] == p0][0]['marking_charges_W74_invariant'] for p0 in dist})
rel = collections.Counter()
for p in props:
    ps = set(p['pair']); rel['marked == fixed pair' if ps == set(FIX74) else ('marked inside cycled triple' if ps <= set(MOV74) else 'marked meets both (one in each)' if ps & set(FIX74) else '?')] += 1
say("relation of marked pair to W7^4's (cycled, fixed) over the 60:", dict(rel)); RES['relation_marked_vs_W74'] = dict(rel)
say("g0 only: marked", pair_of(1, 0), "; cycled", MOV74, "; fixed", FIX74)
good_props = [p for p in props if set(p['pair']) == set(FIX74)]
say("the conjugators marking the fixed pair: commute with W7^4:", [p['commutes_W74'] for p in good_props], "; Delta_5^3 among them:", [p['is_Delta53'] for p in good_props], "; W7^4 -> H7^4:", [(p['conj_W74_is_H74'], p['conj_W74_is_H74_inv']) for p in good_props][:6])

# ------------------------------------------------ the other E7, E6 and all their orders
say("\n== 1b. E7 (nodes 1..7 + theta7 = E7 of theta; 128 orders) and E6 (nodes 1..6 + theta6; 64 orders): clock on W's ring, all orders of the affine product")
def affine_orders(n):
    simple = {k: I8[k - 1] for k in range(1, n + 1)}; simple[0] = -TH[n]
    nodes = list(range(0, n + 1))
    edges = [(i, j) for i in nodes for j in nodes if i < j and ip(simple[i], simple[j]) == -1]
    assert len(edges) == n, edges
    res = []
    for bits in range(2 ** len(edges)):
        before = {x: set() for x in nodes}
        for e, (i, j) in enumerate(edges):
            if (bits >> e) & 1: before[j].add(i)
            else: before[i].add(j)
        order = []; placed = set()
        while len(order) < len(nodes):
            for x in nodes:
                if x not in placed and before[x] <= placed: order.append(x); placed.add(x); break
        res.append(order)
    return res
def storey_scan(n, pw_list):
    out = {}
    for order in affine_orders(n):
        M = word(order, STH[n]); o = pord(perm(M))
        row = {}
        for pw in pw_list:
            if o % pw: row[pw] = 'n/a'; continue
            Mp = mpow(M, o // pw); r = ring_action(perm(Mp), RRW)
            row[pw] = None if r is None else cyc_str(r[0]) + ("" if r[1] == 1 else "[-]")
        out[tuple(order)] = (o, row)
    return out
for n, pws in ((7, (3, 2, 4)), (6, (2, 3))):
    sc = storey_scan(n, pws)
    say(f"E{n}: {len(sc)} orders; element orders {dict(collections.Counter(v[0] for v in sc.values()))}")
    for pw in pws:
        cnt = collections.Counter(str(v[1][pw]) for v in sc.values())
        say(f"   clock of order {pw} (M^(ord/{pw})) on the ring:", dict(cnt))
    RES[f'E{n}_orders'] = {pw: dict(collections.Counter(str(v[1][pw]) for v in sc.values())) for pw in pws}
    RES[f'E{n}_outward_ok'] = True
say("E7 of gamma: its turn is s_gamma W (order 15 there); its clock of three is (s_gamma W)^5 = s_gamma W^5, its clock of five (s_gamma W)^3: on the ring they are rotations (W^5 = identity on the ring):",
    [ (nm, (lambda r: None if r is None else cyc_str(r[0]))(ring_action(perm(M), RRW))) for nm, M in (("(s_g W)^5", mpow(refl(R[gam_i]) @ W, 5)), ("(s_g W)^3", mpow(refl(R[gam_i]) @ W, 3)))])
# conjugacy: which order-3 elements of the turning S_5 are of the class of W7^4 (cycle type)
CT74 = cyc(perm(W74))
tri = []
for sub in itertools.combinations(range(5), 3):
    for cy in ((sub[0], sub[1], sub[2]), (sub[0], sub[2], sub[1])):
        pi = list(range(5)); pi[cy[0]] = cy[1]; pi[cy[1]] = cy[2]; pi[cy[2]] = cy[0]
        tri.append(pi)
# realise a place permutation as an element of the turning W(A4): the reflection in r_ab swaps a, b
def Aperm(pi):
    gens = []
    # decompose into adjacent-free transpositions by bubble sort
    arr = list(pi); ms = []
    for i in range(5):
        for j in range(4 - i):
            if arr[j] > arr[j + 1]: arr[j], arr[j + 1] = arr[j + 1], arr[j]; ms.append((j, j + 1))
    M = I8.copy()
    for (a, b) in reversed(ms): M = refl(np.array(R[RRW[(a, b)]])) @ M
    return M
# verify decomposition by acting
def realise(pi):
    for trial in (pi, [pi.index(x) for x in range(5)]):
        M = Aperm(trial); r = ring_action(perm(M), RRW)
        if r is not None and list(r[0]) == list(pi): return M
    return None
cl_ok = 0; types = collections.Counter()
for pi in tri:
    M = realise(pi)
    if M is not None: cl_ok += 1; types[str(cyc(perm(M)))] += 1
say("the 20 three-cycles of S_5 realised by turning-A4 Weyl elements: cycle types on the roots:", dict(types), "; W7^4 type:", CT74)

# ------------------------------------------------ 2. content of a place
say("\n== 2. the content of a place (reading A kinds): which places each root involves")
Y5 = [[int(5 * v) for v in l['yp']] for l in LA]
def involved(v5):
    a = sorted(set(abs(x) for x in v5))
    if all(x == 0 for x in v5): return ()
    if 5 in a: return tuple(i for i in range(5) if abs(v5[i]) == 5)           # a step: two places
    if 4 in a: return tuple(i for i in range(5) if abs(v5[i]) == 4)           # one place
    if 3 in a: return tuple(i for i in range(5) if abs(v5[i]) == 3)           # a pair
    return None
SET = [involved(y) for y in Y5]
assert all(s is not None for s in SET)
kinds_order = ['Q', 'Qbar', 'u^c', 'ubar(u)', 'd^c', 'dbar', 'L', 'Lbar', 'e^c', 'ebar', 'nu^c/singlet', 'X', 'gluon', 'W']
MAT = [i for i in range(N) if KIND[i] in ('Q', 'u^c', 'd^c', 'L', 'e^c')]
say("matter M_A (Q, u^c, d^c, L, e^c):", len(MAT))
def where(S_, cyc_=(0, 1, 2), fix_=(3, 4)):
    s = set(S_)
    if not s: return 'none'
    if s <= set(cyc_): return 'only {0,1,2}'
    if s <= set(fix_): return 'only {3,4}'
    return 'mixed'
tab = {}
for k in kinds_order:
    ids = [i for i in range(N) if KIND[i] == k]
    sizes = collections.Counter(len(SET[i]) for i in ids)
    wh = collections.Counter(where(SET[i]) for i in ids)
    pl = collections.Counter(SET[i] for i in ids)
    chg = collections.Counter((LA[i]['col'], LA[i]['wk'], str(LA[i]['Y']), str(LA[i]['Q'])) for i in ids)
    tab[k] = dict(n=len(ids), places_per_root=dict(sizes), where=dict(wh), by_places={str(a): b for a, b in sorted(pl.items())}, charges={str(a): b for a, b in chg.items()})
    say(f"  {k:12} n={len(ids):3} places/root {dict(sizes)} where {dict(wh)}")
    say(f"       place sets: {dict(sorted(pl.items()))}")
    say(f"       (colour, weak, Y, Q) counts: {dict(chg)}")
RES['kind_places'] = tab
# per place content (matter)
say("\nper place q: matter roots with S = {q} and with q in S (multiplicity)")
pc = {}
for q in range(5):
    one = collections.Counter(KIND[i] for i in MAT if SET[i] == (q,))
    anyq = collections.Counter(KIND[i] for i in MAT if q in SET[i])
    pc[q] = dict(only_q=dict(one), contains_q=dict(anyq))
    say(f"  q={q}: S={{q}}: {dict(one)} ({sum(one.values())}); q in S: {dict(anyq)} ({sum(anyq.values())})")
RES['place_content'] = pc
SMgen = dict(Q=6, **{'u^c': 3, 'd^c': 3, 'L': 2, 'e^c': 1})
say("standard model generation (15 Weyl fermions, + nu^c = 16):", SMgen)
say("one place carries each of Q, u^c, e^c once (6, 3, 1) and every d^c, L in two places: the per-place multiset (half weight on pair kinds) has Q 6, u^c 3, e^c 1, d^c 6, L 4 = twice the d^c and L of a generation:",
    {k: Fr(sum(Fr(1, len(SET[i])) for i in MAT if KIND[i] == k and 0 in SET[i])) for k in ('Q', 'u^c', 'd^c', 'L', 'e^c')})
# charge table of the candidate generation: kinds with exact (colour, weak, Y)
say("exact charge table, matter (colour dim, weak dim, Y = f/6, Q):")
for k in ('Q', 'u^c', 'd^c', 'L', 'e^c'):
    chg = collections.Counter((LA[i]['col'], LA[i]['wk'], str(LA[i]['Y']), str(LA[i]['Q'])) for i in MAT if KIND[i] == k)
    say("   ", k, dict(chg))

# ------------------------------------------------ 3. anomalies of the candidate sets
say("\n== 3. anomaly sums (SU3^3, SU3^2 Y, SU2^2 Y, Y^3, grav, Witten) of candidate sets under G_A = (C_A, gamma, Y_A) and under the marking charges Y_A/5 - cT_m")
def cand(P, mode):
    ids = []; wts = []
    for i in MAT:
        s = set(SET[i]); inter = s & set(P)
        if mode == 'S⊂P' and s and s <= set(P): ids.append(i); wts.append(1)
        elif mode == 'S∩P≠∅' and inter: ids.append(i); wts.append(1)
        elif mode == 'weighted' and inter: ids.append(i); wts.append(Fr(len(inter), len(s)))
    return ids, wts
YA = YAv
cands = {"place 0": (0,), "place 1": (1,), "place 3": (3,), "cycled {0,1,2}": (0, 1, 2), "fixed {3,4}": (3, 4), "all five": (0, 1, 2, 3, 4), "pair {1,2}": (1, 2)}
AN = {}
for nm, P in cands.items():
    for mode in ('S⊂P', 'S∩P≠∅', 'weighted'):
        ids, wts = cand(P, mode)
        a = anom(YA, ids, wts if mode == 'weighted' else None)
        nwk = sum(wt for i, wt in zip(ids, wts) if LA[i]['wk'] == '2')
        row = dict(n=len(ids), weight=str(sum(Fr(w) for w in wts)), anom_YA={k: str(v) for k, v in a.items()}, free_YA=bool(free(a)))
        for m in (0, 1, 2, 3, 4):
            am = anom(Ym(m), ids, wts if mode == 'weighted' else None); row[f'mark{m}'] = {k: str(v) for k, v in am.items()}; row[f'free_mark{m}'] = bool(free(am))
        AN[f"{nm} | {mode}"] = row
        say(f"  {nm:15} {mode:8} n={len(ids):3} wt={row['weight']:>5}  Y_A: {row['anom_YA']} free={row['free_YA']};  marking m=0..4 free: {[row[f'free_mark{m}'] for m in range(5)]}")
RES['anomalies'] = AN
# vector-like partners: set plus conjugates
ids, wts = cand((3, 4), 'S⊂P')
say("fixed pair {3,4} matter with S in {3,4}: kinds", dict(collections.Counter(KIND[i] for i in ids)), "(these are Q (S={q}) u^c e^c and d^c, L only if both places are 3,4)")
# the chiral matter anomaly-free combination test: is the sum over (cycled) + (fixed) vector-like? check conjugation: matter+ mirror sets
allids = MAT
a_all = anom(YA, allids); say("all matter M_A (100) under Y_A:", {k: str(v) for k, v in a_all.items()})
RES['all100'] = {k: str(v) for k, v in a_all.items()}


# all subsets of places, and the per-place generation inside a triple
say("\n== 3b. every set of places P (matter roots with S inside P): anomaly sums; the per-place generation Gen_q = {Q,u^c,e^c on q} + {d^c,L on the pair T-q}")
subs = {}
for k in range(1, 6):
    for P in itertools.combinations(range(5), k):
        ids = [i for i in MAT if SET[i] and set(SET[i]) <= set(P)]
        a = anom(YA, ids)
        subs[str(P)] = dict(k=k, n=len(ids), free=bool(free(a)), anom={kk: str(v) for kk, v in a.items()})
say("free sets by size k:", {k: [P for P, d in subs.items() if d['k'] == k and d['free']] for k in range(1, 6)})
say("SU(3)^3 by size k (all sets of one size agree):", {k: sorted(set(d['anom']['su3_3'] for d in subs.values() if d['k'] == k)) for k in range(1, 6)}, "; counts n:", {k: sorted(set(d['n'] for d in subs.values() if d['k'] == k)) for k in range(1, 6)})
RES['subsets'] = subs
gens = {}
for T in itertools.combinations(range(5), 3):
    for q in T:
        pr = tuple(x for x in T if x != q)
        ids = [i for i in MAT if SET[i] == (q,) or SET[i] == pr]
        a = anom(YA, ids)
        gens[f"T={T} q={q}"] = dict(n=len(ids), kinds=dict(collections.Counter(KIND[i] for i in ids)), free=bool(free(a)), anom={kk: str(v) for kk, v in a.items()})
say("Gen_q (T, q): all 30 free:", all(d['free'] for d in gens.values()), "; sizes:", set(d['n'] for d in gens.values()), "; kinds:", [dict(d['kinds']) for d in list(gens.values())[:1]])
RES['gens'] = gens
# the three Gen_q of the cycled triple, W7^4 permutes them?
p74 = perm(W74)
kind_kept = sum(1 for i in range(N) if KIND[p74[i]] == KIND[i])
say("W7^4 keeps the kind of", kind_kept, "of 240 roots; maps S to pi(S) for matter roots:", all(set(SET[p74[i]]) == set(pi74[a] for a in SET[i]) for i in range(N)))
G0 = {q: {i for i in MAT if SET[i] == (q,) or SET[i] == tuple(x for x in (0, 1, 2) if x != q)} for q in (0, 1, 2)}
say("W7^4 permutes Gen_0 -> Gen_1 -> Gen_2 -> Gen_0 (as sets of roots):", [ {int(p74[i]) for i in G0[q]} == G0[(q + 1) % 3] for q in (0, 1, 2)])
RES['W74_permutes_gens'] = [ {int(p74[i]) for i in G0[q]} == G0[(q + 1) % 3] for q in (0, 1, 2)]
say("the rest (100 - 45 = 55: S meeting {3,4}): kinds", dict(collections.Counter(KIND[i] for i in MAT if SET[i] and not set(SET[i]) <= {0, 1, 2})), "anomaly", {k: str(v) for k, v in anom(YA, [i for i in MAT if SET[i] and not set(SET[i]) <= {0, 1, 2}]).items()})

# ------------------------------------------------ marked pair against the 64 chiral roots' places
say("\n== 2b. the 64 old matter roots pulled back, g'^-1(M_B), and the places they involve; marked pair")
occ_rows = []
for (s, k), (hits, gp, gMB) in MARK.items():
    occ = collections.Counter(); sizes = collections.Counter()
    for i in gMB:
        for q in SET[i]: occ[q] += 1
        sizes[len(SET[i])] += 1
    occ_rows.append(((s, k), hits, tuple(occ[q] for q in range(5)), dict(sizes)))
distinct = collections.Counter((r[1], r[2], str(sorted(r[3].items()))) for r in occ_rows)
say("(marked pair, occupation of the five places by the 64 roots, sizes of S):", dict(distinct))
RES['occupation'] = {str(k): v for k, v in distinct.items()}
for (s, k), hits, occv, sz in occ_rows[:1]:
    pass
g0m = MARK[(1, 0)]
say("g0: kinds of g0^-1(M_B) by place sets (reading A):", dict(collections.Counter((KIND[i], SET[i]) for i in g0m[2])))

# ------------------------------------------------ 4. reading B ring
say("\n== 4. the hub-less turn H: its ring of five = g0(cT_a); clocks of H's storeys; the four copies")
vH = [mv(g0, cT[a]) for a in range(5)]
RRH = ring_roots(vH); assert RRH is not None
for nm, M in (("H7^4", H74), ("H7^8", mpow(TURN["H7"], 8)), ("H6^2", H62), ("H6^3", mpow(TURN["H6"], 3)), ("H8", H), ("F=s7s8", Fm), ("W7^4", W74), ("W6^3", W63), ("H8^10", mpow(H, 10))):
    r = ring_action(perm(M), RRH)
    say(f"  {nm:8} on H's ring places: {None if r is None else (cyc_str(r[0]), 'sign %+d' % r[1])}")
RES['H_ring'] = {nm: (lambda r: None if r is None else [cyc_str(r[0]), r[1]])(ring_action(perm(M), RRH)) for nm, M in (("H7^4", H74), ("H6^2", H62), ("H6^3", mpow(TURN["H6"], 3)), ("H8", H), ("F", Fm), ("W7^4", W74), ("W6^3", W63))}
# also the hubless E7/E6 over all their orders, for H's own ring
H7tab = {}
def hub_scan(n, pws):
    out = collections.defaultdict(collections.Counter)
    for order in affine_orders(n):
        # hub-less turn: the finite reflections only (no closing root), orders of the n-node tree  -- run 1862's H_n uses the hub-less ordering; here: all orders of the product of nodes 1..n except the hub (node 4)
        nodes = [k for k in range(1, n + 1) if k != 4]
        pass
    return out
# H_n with all orders of the seven reflections of the three arms (nodes 1,2,3,5,6,7,8 + closing root): n=8 only on the E8 hubless; E7/E6 hubless: nodes without 4 plus theta_n
HE = {}
for n, pws in ((7, (3, 2, 4)), (6, (2, 3))):
    nodes = [k for k in range(1, n + 1) if k != 4]
    simple = {k: I8[k - 1] for k in range(1, n + 1)}
    edges = [(i, j) for i in nodes for j in nodes if i < j and ip(simple[i], simple[j]) == -1]
    cnt = {pw: collections.Counter() for pw in pws}
    for bits in range(2 ** len(edges)):
        before = {x: set() for x in nodes}
        for e, (i, j) in enumerate(edges):
            if (bits >> e) & 1: before[j].add(i)
            else: before[i].add(j)
        order = []; placed = set()
        while len(order) < len(nodes):
            for x in nodes:
                if x not in placed and before[x] <= placed: order.append(x); placed.add(x); break
        M = word(order, None); o = pord(perm(M))
        for pw in pws:
            if o % pw: cnt[pw]['order %d not divisible' % o] += 1; continue
            r = ring_action(perm(mpow(M, o // pw)), RRH)
            cnt[pw][None if r is None else cyc_str(r[0])] += 1
    HE[n] = {pw: {str(k): v for k, v in c.items()} for pw, c in cnt.items()}
    say(f"hub-less E{n} (nodes without the hub, no closing root; {len(edges)} edges, {2**len(edges)} orders): clock of orders {pws} on H's ring:", HE[n])
RES['H_hubless_orders'] = HE
# copies against H's places (old matter, copy 1..4)
copy_of = {i: ln9.RB['labels'][i]['copy'] for i in M_B}
def v5H(i): return [int(5 * fip(R[i], vH[a])) for a in range(5)]
tabH = collections.Counter(); 
for i in M_B:
    v5 = v5H(i); S_ = involved(v5); tabH[(copy_of[i], S_, ln9.RB['labels'][i]['name'])] += 1
bycopy = collections.defaultdict(collections.Counter)
for (c, S_, nm), n_ in tabH.items(): bycopy[c][(S_, nm)] += n_
for c in sorted(bycopy): say(f"  copy {c}: (places involved (H's ring), name) -> count:", dict(sorted(bycopy[c].items(), key=lambda kv: str(kv[0]))))
RES['copies_vs_H_places'] = {str(c): {str(k): v for k, v in d.items()} for c, d in bycopy.items()}
occH = {c: collections.Counter() for c in (1, 2, 3, 4)}
for i in M_B:
    for q in involved(v5H(i)): occH[copy_of[i]][q] += 1
say("occupation of H's places by each old copy:", {c: [occH[c][q] for q in range(5)] for c in occH})
RES['occH'] = {c: [occH[c][q] for q in range(5)] for c in occH}
# E_a places of CRY-981: ring order of H is E_-1 -> E_3 -> E_2 -> E_1 -> E_0; F = (E1 E2 E3)
say("CRY-981: H sends E_-1 -> E_3 -> E_2 -> E_1 -> E_0 -> E_-1 and F = (E_1 E_2 E_3). In H-ring numbering with place 0 = E_-1: E_-1,E_3,E_2,E_1,E_0 = 0,1,2,3,4; F cycles places 1,2,3 and fixes 0,4 (adjacent): the same shape as W7^4 on W's ring (cycled three adjacent, fixed two adjacent), if this numbering matches g0 cT (see the line for F above).")

# ------------------------------------------------ 5. the group on the five places
say("\n== 5. the group the storeys' clocks generate on the five places and on the roots")
pi63 = ring_action(perm(W63), RRW)[0]; pi8 = ring_action(perm(W), RRW)[0]
Sg = PermutationGroup([Permutation(list(pi63)), Permutation(list(pi74)), Permutation(list(pi8))])
say("<swap, 3-cycle, 5-cycle> on the places: order", Sg.order(), "(S_5 = 120);", "<swap,3-cycle>:", PermutationGroup([Permutation(list(pi63)), Permutation(list(pi74))]).order())
RES['places_group_order'] = int(Sg.order())
Gl = PermutationGroup([Permutation([int(v) for v in perm(M)]) for M in (W63, W74, W)])
say("lifted to the 240 roots: <W6^3, W7^4, W8> order", Gl.order())
RES['lift_order'] = int(Gl.order())
G2 = PermutationGroup([Permutation([int(v) for v in perm(M)]) for M in (W63, W74)])
say("<W6^3, W7^4> on the roots: order", G2.order(), "; centre order", G2.center().order())
# W(A4) of the turning roots
Aref = [Permutation([int(v) for v in perm(refl(R[RRW[(a, b)]]))]) for a in range(5) for b in range(a + 1, 5)]
WA4 = PermutationGroup(Aref); say("W(A4) of the turning roots: order", WA4.order(), "; contained in <W6^3,W7^4,W8>:", all(Gl.contains(x) for x in Aref), "; <W6^3,W7^4> equals W(A4)?", G2.order() == WA4.order())
RES['WA4'] = dict(order=int(WA4.order()), in_lift=bool(all(Gl.contains(x) for x in Aref)))
# kernel on the places
pl_kernel = [g for g in Gl.generate()] if Gl.order() <= 20000 else None
if pl_kernel is not None:
    ker = [g for g in pl_kernel if all(ring_action(np.array(g.array_form), RRW) is not None and ring_action(np.array(g.array_form), RRW)[0] == tuple(range(5)) for _ in [0])] if False else None
kern_order = int(Gl.order()) // 120 if Gl.order() % 120 == 0 else None
say("kernel of the map to S_5 has order", kern_order)
RES['kernel_order'] = kern_order
# run1860 groups: SL(2,5) x C5 (600), S_3, SL(2,3): compare orders
say("run 1860 braid groups: S_3 (6), SL(2,3) (24), SL(2,5) x C_5 (600); W(A4) = S_5 (120)")
# structure of the lift: centre and derived
say("centre of the lift:", Gl.center().order(), "; derived subgroup order:", Gl.derived_subgroup().order())
RES['lift_centre'] = int(Gl.center().order()); RES['lift_derived'] = int(Gl.derived_subgroup().order())

json.dump(RES, open(D / "results.json", "w"), indent=1, default=lambda o: int(o) if isinstance(o, np.integer) else str(o))
say(f"done in {time.time() - T0:.1f}s")
open(D / "out.txt", "w").write("\n".join(OUT) + "\n")
