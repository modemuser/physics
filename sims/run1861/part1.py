"""Run 1861, Part 1: Garside bridges Delta_p = a_p b_p a_p between the clocks of W and H (exact: 8x8 integers, 240-root permutations)."""
import sys, json, collections, itertools, time
sys.dont_write_bytecode = True
sys.path.insert(0, "<local-path>")
from common import *   # R, IDX, W matrices Wm, Hm, G, GI, GP, LA, LB, ln9 names
import numpy as np, sympy as sp
import lib_batch9 as ln9
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
I8_ = np.eye(8, dtype=np.int64)
def mp(M, k):
    if k < 0: M = np.rint(np.linalg.inv(M.astype(float))).astype(np.int64); k = -k
    return np.linalg.matrix_power(M, k)
def inv8(M): return np.rint(np.linalg.inv(M.astype(float))).astype(np.int64)
def order8(M):
    P = M.copy(); k = 1
    while not (P == I8_).all(): P = P @ M; k += 1; assert k < 10000
    return k
def eq(A, B): return bool((A == B).all())
def nullsp(M):
    ns = sp.Matrix(M.tolist()).nullspace(); return [list(map(str, v)) for v in ns]
Cg = ln9.C8.astype(np.int64)
_W15 = np.linalg.matrix_power(Wm, 15)
_ng = [i for i in range(240) if (_W15 @ R[i] == -R[i]).all()]
assert len(_ng) == 2
gamma = R[_ng[0]].copy()
a2 = np.eye(8, dtype=np.int64)[1]
bW = ln9.B_A.astype(np.int64); bH = G @ bW
say("ln9.GAMMA0 =", ln9.GAMMA0.tolist(), "(not the root negated by W^15 in this basis)")
say("setup: g W g^-1 = H:", eq(G @ Wm @ GI, Hm), "; gamma =", gamma.tolist(), "; W^15 gamma = -gamma:", eq(mp(Wm, 15) @ gamma, -gamma), "; H b_H = b_H:", eq(Hm @ bH, bH), "; W b_W = b_W:", eq(Wm @ bW, bW))
def ipv(u, v): return int(np.asarray(u) @ Cg @ np.asarray(v))
say("<gamma,alpha_2> =", ipv(gamma, a2), " <b_W,b_H> =", ipv(bW, bH), " |b|^2 =", ipv(bW, bW), ipv(bH, bH))
# H's own mirror: H^15 = s_alpha2
say("H^15 = s_alpha2:", eq(mp(Hm, 15), I8_ - np.outer(a2, Cg @ a2)))
clk = {p: (mp(Wm, 30 // p), mp(Hm, 30 // p)) for p in (2, 3, 5)}
D = {}
say("\n== (a) Delta_p = a b a")
for p in (2, 3, 5):
    a, b = clk[p]
    assert eq(a @ b @ a, b @ a @ b)
    d = a @ b @ a; D[p] = d
    di = inv8(d)
    r = {}
    r["order"] = order8(d); r["det"] = int(round(np.linalg.det(d.astype(float))))
    r["fixed_space_dim"] = 8 - int(sp.Matrix((d - I8_).tolist()).rank())
    r["d a d^-1 = b"] = eq(d @ a @ di, b); r["d b d^-1 = a"] = eq(d @ b @ di, a)
    r["charpoly"] = str(sp.factor(sp.Matrix(d.tolist()).charpoly().as_expr()))
    for nm, v in (("gamma", gamma), ("alpha_2", a2), ("b_W", bW), ("b_H", bH)):
        im = d @ v
        r[f"Delta {nm}"] = im.tolist(); r[f"Delta {nm} = +-{nm}"] = (eq(im, v) and "fixed") or (eq(im, -v) and "negated") or "moved"
        r[f"<Delta {nm}, {nm}>"] = ipv(im, v)
    d2 = d @ d
    r["Delta^2 order"] = order8(d2)
    r["Delta^2 = -1"] = eq(d2, -I8_)
    r["Delta^2 fixed space dim"] = 8 - int(sp.Matrix((d2 - I8_).tolist()).rank())
    r["Delta^2 charpoly"] = str(sp.factor(sp.Matrix(d2.tolist()).charpoly().as_expr()))
    # is Delta^2 a power of W or H (times +-1)?
    found = []
    for j in range(30):
        for sgn in (1, -1):
            if eq(d2, sgn * mp(Wm, j)): found.append(f"{sgn}*W^{j}")
            if eq(d2, sgn * mp(Hm, j)): found.append(f"{sgn}*H^{j}")
    r["Delta^2 = +-W^j or +-H^j"] = found
    # is Delta^2 central in <a,b> (check commutes), and a power of a b?
    r["Delta^2 commutes with a,b"] = eq(d2 @ a, a @ d2) and eq(d2 @ b, b @ d2)
    ab = a @ b
    r["(ab)^3 = Delta^2"] = eq(mp(ab, 3), d2)
    r["Delta W Delta^-1 = H (whole turn)"] = eq(d @ Wm @ di, Hm)
    r["Delta W Delta^-1 = H^-1"] = eq(d @ Wm @ di, inv8(Hm))
    r["Delta H Delta^-1 = W"] = eq(d @ Hm @ di, Wm)
    # which clocks does Delta carry? Delta W^k Delta^-1 vs H^k for each k
    r["k with Delta W^k Delta^-1 = H^k"] = [k for k in range(1, 31) if eq(d @ mp(Wm, k) @ di, mp(Hm, k))]
    r["k with Delta W^k Delta^-1 = H^-k"] = [k for k in range(1, 31) if eq(d @ mp(Wm, k) @ di, mp(Hm, -k))]
    RES[f"Delta_{p}"] = r
    say(f"p={p}:", json.dumps({k: v for k, v in r.items()}))
say("\n== (b) commutation, products")
res = {}
for p, q in ((2, 3), (2, 5), (3, 5)):
    res[f"[Delta_{p},Delta_{q}]=1"] = eq(D[p] @ D[q], D[q] @ D[p])
say(json.dumps(res)); RES["commute"] = res
cW = [(sgn, j) for sgn in (1, -1) for j in range(30)]
def classify_conj(x):
    """x W x^-1 = H ?  then x = g c, c = g^-1 x in C(W) = <W> x <-1>"""
    if not eq(x @ Wm @ inv8(x), Hm): return None
    c = inv8(G) @ x
    for sgn, j in cW:
        if eq(c, sgn * mp(Wm, j)): return (sgn, j)
    return "NOT in C(W)?"
prods = {}
for perm in itertools.permutations((2, 3, 5)):
    x = I8_
    for p in perm: x = x @ D[p]
    nm = "".join(f"D{p}" for p in perm)
    prods[nm] = dict(order=order8(x), conj_W_to_H=classify_conj(x), conj_W_to_Hinv=eq(x @ Wm @ inv8(x), inv8(Hm)), conj_W_to_W=eq(x @ Wm @ inv8(x), Wm))
    # also powers/inverses
    for sub in ((2, 3), (2, 5), (3, 5)):
        pass
say(json.dumps(prods)); RES["products_of_three"] = prods
# all words of length <=4 in D2,D3,D5 and inverses: any conjugator of W onto H?
gens = {"D2": D[2], "D3": D[3], "D5": D[5]}
seen = {I8_.tobytes(): ""}; frontier = [(I8_, "")]; hits = []
for depth in range(8):
    nf = []
    for M, w in frontier:
        for nm, g_ in gens.items():
            for e in (1, -1):
                N = M @ (g_ if e == 1 else inv8(g_)); key = N.tobytes()
                if key in seen: continue
                seen[key] = w + nm + ("" if e == 1 else "^-1") + " "; nf.append((N, seen[key]))
                if eq(N @ Wm @ inv8(N), Hm): hits.append((seen[key], classify_conj(N)))
    frontier = nf
    if len(seen) > 200000: break
say("group generated by Delta_2, Delta_3, Delta_5: BFS size (capped 200000):", len(seen), "; conjugators of W onto H found among words:", len(hits), hits[:5])
RES["delta_group"] = dict(bfs_size=len(seen), capped=len(seen) > 200000, conjugators=hits[:10])
# is W itself / H inside? Is the Delta group normalising <W>? check x W x^-1 in <W>

say("\n== Delta_5 powers")
d5 = D[5]; pw = {}
for m in range(1, 21):
    x = mp(d5, m)
    pw[m] = dict(conj_W_to_H=classify_conj(x), W_to=None)
    cw = x @ Wm @ inv8(x)
    for j in range(30):
        if eq(cw, mp(Hm, j)): pw[m]["W_to"] = f"H^{j}"
        if eq(cw, mp(Wm, j)): pw[m]["W_to"] = f"W^{j}"
say(json.dumps({m: v for m, v in pw.items() if v["conj_W_to_H"] is not None or v["W_to"]}))
RES["delta5_powers"] = pw
x3 = mp(d5, 3)
say("Delta_5^10 = -1:", eq(mp(d5, 10), -I8_), "; Delta_5^3 = g W^24:", eq(x3, G @ mp(Wm, 24)), "; Delta_5^3 H Delta_5^-3 =", [f"W^{j}" for j in range(30) if eq(x3 @ Hm @ inv8(x3), mp(Wm, j))], [f"H^{j}" for j in range(30) if eq(x3 @ Hm @ inv8(x3), mp(Hm, j))])
say("Delta_5^3 conjugates W^k -> H^k for k:", [k for k in range(1, 31) if eq(x3 @ mp(Wm, k) @ inv8(x3), mp(Hm, k))], "; order of Delta_5^3:", order8(x3), "; det", int(round(np.linalg.det(x3.astype(float)))))
RES["delta5_cubed"] = dict(eq_gW24=eq(x3, G @ mp(Wm, 24)), order=order8(x3))
for nm, x in (("D5^3 D2", x3 @ D[2]), ("D5^3 D3", x3 @ D[3]), ("D2 D5^3", D[2] @ x3), ("D3 D5^3", D[3] @ x3)):
    say(nm, "conj W->H:", classify_conj(x), "order", order8(x))
say("\n== (c) involutions in g C(W) and g u C(W)")
def invol(M): return eq(M @ M, I8_)
def mats_gC():
    return [(sgn, j, G @ (sgn * mp(Wm, j))) for sgn in (1, -1) for j in range(30)]
inv_list = [(sgn, j, M) for sgn, j, M in mats_gC() if invol(M)]
say("involutions in g C(W) (s W s = H, s^2 = 1):", [(s, j) for s, j, _ in inv_list])
def describe(M):
    ev = sp.Matrix(M.tolist()); dim_m1 = 8 - int(sp.Matrix((M - I8_).tolist()).rank() if False else 0)
    r_minus = int(sp.Matrix((M + I8_).tolist()).rank())   # rank(M+1) = dim of +1 eigenspace
    d_minus1 = 8 - r_minus; d_plus1 = 8 - int(sp.Matrix((M - I8_).tolist()).rank())
    rev = [i for i in range(240) if eq(M @ R[i], -R[i])]
    return dict(dim_minus1=d_minus1, dim_plus1=d_plus1, trace=int(np.trace(M)), roots_negated=len(rev), det=int(round(np.linalg.det(M.astype(float)))))
RES["invol_gCW"] = []
for sgn, j, M in inv_list:
    d = describe(M); d.update(sgn=sgn, j=j)
    # maximal orthogonal set of negated roots (greedy), number of orthogonal reflections
    rev = [i for i in range(240) if eq(M @ R[i], -R[i])]
    orth = []
    for i in rev:
        if all(ipv(R[i], R[k]) == 0 for k in orth): orth.append(i)
    d["greedy_orthogonal_negated_roots"] = len(orth)
    prod = I8_
    for i in orth: prod = prod @ (I8_ - np.outer(R[i], Cg @ R[i]))
    d["is_product_of_those_reflections"] = eq(prod, M)
    d["exchanges_W_and_H"] = eq(M @ Hm @ M, Wm)
    d["commutes_with_g"] = eq(M @ G, G @ M)
    d["is_minus_identity_times"] = eq(M, -I8_)
    RES["invol_gCW"].append(d); say(json.dumps(d))
# conjugator W -> W^-1 by cyclic shifts of reflection products
refl = lambda r: I8_ - np.outer(r, Cg @ r)
S = {k: refl(I8_[k - 1]) for k in range(1, 9)}
# nine reflections: theta, simple nodes
THETA = np.array(ln9.THETA8, dtype=np.int64)
facs = [("t", refl(THETA))] + [(k, S[k]) for k in reversed(ln9.OUT_ORDER_8)]   # W = prod facs left to right
Wchk = I8_
for _, f in facs: Wchk = Wchk @ f
assert eq(Wchk, Wm), "W factorisation"
names = [n for n, _ in facs]; fm = dict(facs)
target = list(reversed(names))
from collections import deque
start = tuple(names); seen = {start: I8_}; dq = deque([start]); found = None
def commute(x, y): return eq(fm[x] @ fm[y], fm[y] @ fm[x])
while dq and found is None:
    st = dq.popleft(); u = seen[st]
    nxt = []
    x = st[0]; nxt.append((st[1:] + (x,), fm[x] @ u))          # W' = x W x  (u' = x u)
    y = st[-1]; nxt.append(((y,) + st[:-1], fm[y] @ u))         # W' = y W y
    for i in range(8):
        if commute(st[i], st[i + 1]):
            l = list(st); l[i], l[i + 1] = l[i + 1], l[i]; nxt.append((tuple(l), u))
    for ns, nu in nxt:
        if ns not in seen:
            seen[ns] = nu; dq.append(ns)
            if list(ns) == target: found = nu; break
say("conjugator W -> W^-1 found by cyclic shifts:", found is not None, "visited", len(seen))
U = found
assert eq(U @ Wm @ inv8(U), inv8(Wm))
Y0 = G @ U      # Y0 W Y0^-1 = g W^-1 g^-1 = H^-1
assert eq(Y0 @ Wm @ inv8(Y0), inv8(Hm))
inv_list2 = []
for sgn in (1, -1):
    for j in range(30):
        M = Y0 @ (sgn * mp(Wm, j))
        if invol(M): inv_list2.append((sgn, j, M))
say("involutions s with s W s = H^-1 among Y0 C(W):", len(inv_list2))
RES["invol_for_Hinv"] = []
for sgn, j, M in inv_list2:
    d = describe(M); d.update(sgn=sgn, j=j)
    rev = [i for i in range(240) if eq(M @ R[i], -R[i])]
    orth = []
    for i in rev:
        if all(ipv(R[i], R[k]) == 0 for k in orth): orth.append(i)
    d["greedy_orthogonal_negated_roots"] = len(orth)
    prod = I8_
    for i in orth: prod = prod @ refl(R[i])
    d["is_product_of_those_reflections"] = eq(prod, M)
    d["orthogonal_roots_simple_coords"] = [R[i].tolist() for i in orth]
    d["their_A_kinds"] = [LA[i]["kind"] for i in orth]; d["their_B_classes"] = [LB[i]["cls"] for i in orth]
    d["s W s = H^-1"] = eq(M @ Wm @ M, inv8(Hm)); d["s H^-1 s = W"] = eq(M @ inv8(Hm) @ M, Wm)
    d["s b_W = +-b_H"] = (eq(M @ bW, bH) and "+") or (eq(M @ bW, -bH) and "-") or "no"
    RES["invol_for_Hinv"].append(d); say(json.dumps(d))
# is -1 times an involution also? note -s is an involution too: report those with s (s in coset) vs
# (d) labels
say("\n== (d) labels: A-kind -> B class through each bridge")
def coarseB(cls): return "matter" if cls.startswith("matter") else cls
kindA = [LA[i]["kind"] for i in range(240)]
clsB = [coarseB(LB[i]["cls"]) for i in range(240)]
fineB = [LB[i]["cls"] for i in range(240)]
T3A = [str(LA[i]["T3"]) for i in range(240)]; T3B = [str(LB[i]["T3"]) for i in range(240)]
QA = [str(LA[i]["Q"]) for i in range(240)]; QB = [str(LB[i]["Q"]) for i in range(240)]
YA = [str(LA[i]["Y"]) for i in range(240)]; YB = [str(LB[i]["Y"]) for i in range(240)]
def purity(keysA, keysB, perm):
    tab = collections.defaultdict(collections.Counter)
    for i in range(240): tab[keysA[i]][keysB[perm[i]]] += 1
    pure = sum(max(c.values()) for c in tab.values())
    return pure, len(tab), {k: dict(v) for k, v in tab.items()}
def dict_report(perm):
    out = {}
    for nm, (ka, kb) in dict(kind_to_cls=(kindA, clsB), T3=(T3A, T3B), Q=(QA, QB), Y=(YA, YB), odd_even=([ (ipv(R[i], gamma) % 2) for i in range(240)], [ (ipv(R[i], a2) % 2) for i in range(240)])).items():
        pu, n, tab = purity(ka, kb, perm); out[nm] = (pu, n)
    return out
bridges = {"identity": np.arange(240), "g": perm_of(G)}
for p in (2, 3, 5): bridges[f"Delta_{p}"] = perm_of(D[p])
bridges["D2D3D5"] = perm_of(D[2] @ D[3] @ D[5])
for sgn, j, M in inv_list: bridges[f"invol g C(W) ({sgn},{j})"] = perm_of(M)
best = []
for sgn in (1, -1):
    for j in range(30):
        pm = perm_of(G @ (sgn * mp(Wm, j)))
        rep = dict_report(pm); best.append((rep["kind_to_cls"][0] + rep["T3"][0] + rep["Q"][0] + rep["Y"][0], sgn, j, rep))
best.sort(key=lambda t: -t[0])
say("60 conjugators g c: purity of the dictionary (out of 240; kind->B class (14 kinds), T3, Q, Y, odd/even): best 3 and worst")
for t in best[:3] + best[-1:]: say("  ", t[1], t[2], t[3])
RES["dictionary_g_coset_best"] = [(t[1], t[2], t[3]) for t in best[:3]]
RES["dictionary_g_coset_all_odd_even_pure"] = all(t[3]["odd_even"][0] == 240 for t in best)
RES["dictionary_bridges"] = {}
for nm, pm in bridges.items():
    rep = dict_report(pm); RES["dictionary_bridges"][nm] = rep; say(f"  {nm}:", rep)
# full tables for g (identity-times-g) and A kind -> B class
pu_, n_, tt = purity(T3A, T3B, bridges["g"]); say("T3 table through g:", json.dumps(tt)); RES["T3_table_g"] = tt
for nm in ("g",):
    pu, n, tab = purity(kindA, clsB, bridges[nm]); say(f"table {nm}: kind -> B class", json.dumps(tab)); RES["table_g_kind_to_cls"] = tab
json.dump(RES, open("<local-path>", "w"), indent=1, default=str)
open("<local-path>", "w").write("\n".join(OUT))
