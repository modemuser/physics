"""Run 1825: the tick read in its own frame (hub grading, centre lock, g, the nine, the row continued). Exact."""
import json, os, sys, itertools, time
from collections import Counter, defaultdict
from fractions import Fraction as F
import numpy as np

SRC = open("<local-path>").read().split("\ndef main():")[0]
exec(SRC)   # lh, stack, e8, ip, R, CM, CR, ROOTS, RINDEX, analyse, order_of, hub_frame, refl_mat, ARMS, ARMSET, CLASS, KIND, MATTER, tau8, ramanujan ...
HERE = os.path.dirname(os.path.abspath(__file__))
OUTD = {}
T0 = time.time()
def P(*a):
    print(*a, flush=True)
def sv(x):
    return str(x)

I8 = np.eye(8, dtype=np.int64)
def icast(v):
    return tuple(int(x) for x in v)
ONE = lambda i: tuple(int(i == j) for j in range(8))

# ------------------------------------------------------------------ item 1: the hub grading in the tower's own frame
h = R[:, 3].copy()
hist = dict(sorted(Counter(h.tolist()).items()))
n2 = CR[:, 1]; n1 = CR[:, 0]; n3 = CR[:, 2]; n5 = CR[:, 4:8]
tri = (n1 + 2 * n3) % 3
quint = (n5[:, 0] + 2 * n5[:, 1] + 3 * n5[:, 2] + 4 * n5[:, 3]) % 5
Yf = [charges_Y := None]  # placeholder to keep names unique
Y6 = np.array([int(6 * lh.charges.hyper_A(a)) for a in ROOTS])
assert all(6 * lh.charges.hyper_A(a) == int(6 * lh.charges.hyper_A(a)) for a in ROOTS)
Qr = [lh.charges.electric(a) for a in ROOTS]
BLr = [ip(a, lh.BLv) for a in ROOTS]
levels = {}
for L in range(-6, 7):
    idx = np.nonzero(h == L)[0]
    ws = sorted(set(n2[idx].tolist())); cs = sorted(set(zip(n1[idx].tolist(), n3[idx].tolist()))); fs = sorted(set(map(tuple, n5[idx].tolist())))
    trip_set = sorted(set(zip(n2[idx].tolist(), zip(n1[idx].tolist(), n3[idx].tolist()), map(tuple, n5[idx].tolist()))))
    kinds = Counter(KIND[ROOTS[i]] if not CLASS[ROOTS[i]].startswith("matter") else "matter:" + CLASS[ROOTS[i]].split("[")[0][7:].lstrip("-") for i in idx)
    cls = Counter(CLASS[ROOTS[i]].split("[")[0] if CLASS[ROOTS[i]].startswith("matter") else CLASS[ROOTS[i]] for i in idx)
    levels[L] = dict(count=len(idx), weak_dim=len(ws), colour_dim=len(cs), five_dim=len(fs),
                     product=len(ws) * len(cs) * len(fs), tensor_product_of_weight_sets=(len(trip_set) == len(ws) * len(cs) * len(fs) == len(idx)),
                     weak_parity=sorted(set((n2[idx] % 2).tolist())), triality=sorted(set(tri[idx].tolist())), quintality=sorted(set(quint[idx].tolist())),
                     Y6=dict(sorted(Counter(Y6[idx].tolist()).items())), Q=dict(sorted((sv(k), v) for k, v in Counter(Qr[i] for i in idx).items())),
                     BL=dict(sorted((sv(k), v) for k, v in Counter(BLr[i] for i in idx).items())),
                     classes=dict(cls))
OUTD["hub_histogram"] = hist
OUTD["levels"] = levels
for L in range(-6, 7):
    d = levels[L]
    P("level", L, d["count"], "dims(weak,colour,five)=", (d["weak_dim"], d["colour_dim"], d["five_dim"]), "tensor", d["tensor_product_of_weight_sets"], "wk%2", d["weak_parity"], "tri", d["triality"], "quint", d["quintality"], "6Y", d["Y6"])
    P("      Q", d["Q"], "\n      B-L", d["BL"], "\n      classes", d["classes"])
joint = Counter(zip(h.tolist(), Y6.tolist()))
OUTD["joint_h_6Y"] = {f"{a},{b}": c for (a, b), c in sorted(joint.items())}
P("joint (h, 6Y):", sorted(joint.items()))
d_ok = all((h[i] - Y6[i]) % 6 == 0 for i in range(240))
chg = np.array([(h[i] - Y6[i]) // 6 for i in range(240)])
by_def = bool(((h - Y6) == 6 * (R[:, 3] - R[:, 4])).all())
OUTD["h_equals_6Y_mod_6"] = bool(d_ok); OUTD["h_minus_6Y_is_6x(alpha4-alpha5)"] = by_def
OUTD["charge_(h-6Y)/6_hist"] = dict(sorted(Counter(chg.tolist()).items()))
P("h = 6Y mod 6 for all 240:", d_ok, "; h - 6Y = 6(alpha_4 - alpha_5):", by_def, "; charge hist", OUTD["charge_(h-6Y)/6_hist"])

om = lh.solve_cartan([0, 0, 0, 1, 0, 0, 0, 0]); om5 = lh.solve_cartan([0, 0, 0, 0, 1, 0, 0, 0])
Yv = lh.Yv
P("omega_4", om, "omega_5", om5, "6 Yv", tuple(6 * x for x in Yv))
gam = tuple(a - b for a, b in zip(om, om5))
gam_i = icast(gam)
rel = tuple(a - 6 * y for a, y in zip(om, Yv))
assert rel == tuple(6 * g for g in gam), "omega_4 - 6Y != 6 (omega_4 - omega_5)"
P("gamma = omega_4 - omega_5 =", gam_i, " |gamma|^2 =", ip(gam_i, gam_i), " is root:", gam_i in e8.ROOTSET, " class:", CLASS.get(gam_i))
Y_gam = ip(gam_i, Yv); Q_gam = ip(gam_i, lh.Qv); BL_gam = ip(gam_i, lh.BLv)
node_pair_gam = [int(x) for x in (np.array(gam_i) @ CM)]
P("gamma: hub level", gam_i[3], " Y", Y_gam, " Q", Q_gam, " B-L(lh)", BL_gam, " pairings with nodes", node_pair_gam, " copy_of", lh.copy_of(gam_i))
# reflection claim: 6Y = s_gamma(omega_4)
sg = refl_mat(np.array(gam_i))
om_i = np.array(icast(om)); y6 = np.array([int(6 * x) for x in Yv]) if all((6 * x).denominator == 1 for x in Yv) else None
P("6Yv integral:", y6 is not None, y6)
if y6 is not None:
    P("s_gamma(omega_4) == 6 Yv:", bool((sg @ om_i == y6).all()), " |6Yv|^2 =", int(y6 @ CM @ y6), " <omega_4, 6Yv> =", int(om_i @ CM @ y6))
    OUTD["6Y_is_reflection_of_omega4_in_gamma"] = bool((sg @ om_i == y6).all())
    w, dom = hub_frame([int(x) for x in (CM @ y6)])
    P("6Yv to dominant chamber: word length", len(w), " dominant pairings", dom, " (hub weight:", dom == [0, 0, 0, 1, 0, 0, 0, 0], ")")
    OUTD["6Yv_weyl_orbit_of_omega4"] = dom == [0, 0, 0, 1, 0, 0, 0, 0]; OUTD["6Yv_to_dominant_word_len"] = len(w)
    OUTD["6Y_vec"] = icast(y6)
OUTD["omega4"] = icast(om); OUTD["gamma"] = gam_i; OUTD["gamma_class"] = CLASS.get(gam_i); OUTD["gamma_hub_level"] = gam_i[3]
OUTD["gamma_Y"] = sv(Y_gam); OUTD["gamma_Q"] = sv(Q_gam); OUTD["gamma_BL"] = sv(BL_gam); OUTD["gamma_pairings_nodes"] = node_pair_gam
tauv = {j: tau8[j] for j in (1, 2, 3, 4)}
OUTD["gamma_with_tau"] = {j: sv(ip(gam_i, tauv[j])) for j in tauv}
P("<gamma, tau_j> =", OUTD["gamma_with_tau"])
# A5 on nodes 5..8 and the closing node: the six wires
clos = e8.CLOSING
A5 = [ONE(4), ONE(5), ONE(6), ONE(7), clos]
P("A5 chain gram:", [[ip(a, b) for b in A5] for a in A5])
hi5 = tuple(sum(c[i] for c in A5) for i in range(8))
P("highest root of A5 (sum of chain) =", hi5, " = -gamma ?", hi5 == tuple(-x for x in gam_i))
OUTD["gamma_is_minus_highest_root_of_A5(5..8,closing)"] = hi5 == tuple(-x for x in gam_i)
# omega_4, Y as weights of that A5
OUTD["omega4_on_A5_nodes"] = [int(x) for x in [ip(om, a) for a in A5]]
OUTD["Y_on_A5_nodes"] = [sv(ip(Yv, a)) for a in A5]
P("omega_4 pairings with A5 chain (5,6,7,8,closing):", OUTD["omega4_on_A5_nodes"], " Y pairings:", OUTD["Y_on_A5_nodes"])
# relation with other tower directions
for nm, vec in (("Q", lh.Qv), ("B-L(lh)", lh.BLv), ("T3", lh.T3v), ("Z", lh.Zv), ("Y", Yv)):
    P(f"  <omega_4, {nm}> =", ip(om, vec), f"  <gamma, {nm}> =", ip(gam_i, vec))
OUTD["omega4_with"] = {nm: sv(ip(om, vec)) for nm, vec in (("Q", lh.Qv), ("BL", lh.BLv), ("T3", lh.T3v), ("Y", Yv), ("N1", lh.N1), ("N3", lh.N3))}
OUTD["omega4_with_tau"] = {j: sv(ip(om, tauv[j])) for j in tauv}
P("<omega_4, tau_j> =", OUTD["omega4_with_tau"])

# ------------------------------------------------------------------ item 2: the centre lock
res2 = {}
def best_unit(vals, mod, lab):
    ok = []
    for c in range(1, mod):
        if all((h[i] - c * lab[i]) % mod == 0 for i in range(240)):
            ok.append(c)
    return ok
res2["weak_parity_equals_h_mod2"] = bool(all((h[i] - n2[i]) % 2 == 0 for i in range(240)))
res2["h_mod3_equals_c_x_triality"] = best_unit(h, 3, tri)
res2["h_mod5_equals_c_x_quintality"] = best_unit(h, 5, quint)
P("centre lock: h = n2 mod 2:", res2["weak_parity_equals_h_mod2"], " h = c*tri mod 3, c in", res2["h_mod3_equals_c_x_triality"], " h = c*quint mod 5, c in", res2["h_mod5_equals_c_x_quintality"])
# table: level 0 roots by arm membership
L0 = np.nonzero(h == 0)[0]
inarm0 = {}
for p in PRIMES:
    others = [i for i in range(8) if i not in ARMS[p]]
    inarm0[p] = int(sum(1 for i in L0 if all(R[i][o] == 0 for o in others)))
P("level-0 roots (28) by arm:", inarm0)
res2["level0_by_arm"] = inarm0
# tower-frame tower labels vs centre charges: weak doublet in tower labels = n2 odd (pairing with node 2 odd)
OUTD["centre_lock"] = res2

# ------------------------------------------------------------------ the tick for all 256 orders
def tick_of(bits):
    res, fam, comp_ms, ms, aux = analyse(bits)
    cols, f, pdict, orbit = aux
    Wc = []
    for j in range(8):
        v = tuple(int(i == j) for i in range(8))
        t = apply_cols(cols, stack.of_pair(v, 0))
        Wc.append(stack.w_of(t))
    Wm = np.array([[Wc[j][i] for j in range(8)] for i in range(8)], dtype=np.int64)
    fv = np.array([f[a] for a in ROOTS])
    fnode = [int(f[e8.node(i)]) for i in range(8)]
    return Wm, fv, fnode

def mat_pow(M, k):
    out = I8.copy()
    for _ in range(k): out = M @ out
    return out
def mat_order(M, cap=120):
    X = M.copy()
    for k in range(1, cap + 1):
        if (X == I8).all(): return k
        X = M @ X
    return None

COPYIDX = {k: np.array([RINDEX[v] for v in lh.COPIES[k]]) for k in (1, 2, 3, 4)}
PHI4 = np.array([i for i in range(240) if all(R[i][j] == 0 for j in range(4, 8))])      # roots of nodes 1..4
colour_p = (n1 != 0) | (n3 != 0); weak_p = n2 != 0

def tower_label(Rm):
    """label of each row (root coordinates) as in the tower: (coloured, weak, triality, weak parity, 6Y mod 6)."""
    CRm = Rm @ CM
    c1, c3, w2 = CRm[:, 0], CRm[:, 2], CRm[:, 1]
    hh = Rm[:, 3]
    return dict(coloured=((c1 != 0) | (c3 != 0)), weak=(w2 != 0), tri=((c1 + 2 * c3) % 3), wpar=(w2 % 2), h6=(hh % 6),
                exact=[(int(a), int(b), int(c)) for a, b, c in zip(c1, c3, w2)])

def analyse_order(bits, full_detail=False):
    Wm, fv, fnode = tick_of(bits)
    word, dom = hub_frame(fnode)
    G = I8.copy()
    for i in word:
        G = (I8 - np.outer(I8[i], CM[i])) @ G
    Gi = np.rint(np.linalg.inv(G)).astype(np.int64)
    assert (Gi @ G == I8).all()
    img = R @ G.T                                             # rows: G alpha
    assert (img[:, 3] == fv).all(), "h(G alpha) != f(alpha)"
    assert dom == [0, 0, 0, 1, 0, 0, 0, 0]
    # clocks
    Wp = [I8]
    for _ in range(30): Wp.append(Wm @ Wp[-1])
    assert (Wp[30] == I8).all()
    Pm = {p: sum(ramanujan(p, i) * Wp[i] for i in range(30)) for p in PRIMES}
    comp = {p: R @ Pm[p].T for p in PRIMES}
    feel = {p: (comp[p] != 0).any(axis=1) for p in PRIMES}
    CRi = img @ CM
    arm_nz = {p: (CRi[:, ARMS[p]] != 0).any(axis=1) for p in PRIMES}
    inarm = {}
    for p in PRIMES:
        oth = [i for i in range(8) if i not in ARMS[p]]
        inarm[p] = (img[:, oth] == 0).all(axis=1)
    ok_feel_equals_armweight = all((feel[p] == arm_nz[p]).all() for p in PRIMES)
    # conjugation
    Whub = G @ Wm @ Gi
    # exact rule
    rule = True
    for p in PRIMES:
        pred = np.where(fv != 0, fv % p != 0, inarm[p])
        rule &= bool((pred == feel[p]).all())
    # the arms' own sets mapped back
    S = {p: frozenset(np.nonzero(inarm[p])[0].tolist()) for p in PRIMES}
    Vp = {p: frozenset(np.nonzero((comp[p] == 30 * R).all(axis=1))[0].tolist()) for p in PRIMES}
    sets_ok = {p: S[p] == Vp[p] for p in PRIMES}
    # labels: tower label of alpha vs of G alpha
    La = tower_label(R); Lg = tower_label(img)
    same_col = int((La["coloured"] == Lg["coloured"]).sum()); same_wk = int((La["weak"] == Lg["weak"]).sum())
    same_cw = int(((La["coloured"] == Lg["coloured"]) & (La["weak"] == Lg["weak"])).sum())
    same_cwy = int(((La["coloured"] == Lg["coloured"]) & (La["weak"] == Lg["weak"]) & (La["h6"] == Lg["h6"] if False else True)).sum())
    y_same = (Y6 % 6 == Lg["h6"])                        # 6Y(alpha) mod 6 vs f(alpha) mod 6 = 6Y(G alpha) mod 6
    same_cwy = int(((La["coloured"] == Lg["coloured"]) & (La["weak"] == Lg["weak"]) & y_same).sum())
    same_exact = int(sum(1 for a, b in zip(La["exact"], Lg["exact"]) if a == b))
    same_cent = int(((La["tri"] == Lg["tri"]) & (La["wpar"] == Lg["wpar"]) & y_same).sum())
    same_y = int(y_same.sum())
    d = dict(bits=bits, wlen=len(word), G_order=mat_order(G), G_involution=bool((G @ G == I8).all()), trace=int(np.trace(G)),
             ok_feel_equals_armweight=bool(ok_feel_equals_armweight), rule=bool(rule), sets_ok=sets_ok, whub_is_product=None,
             same_col=same_col, same_wk=same_wk, same_cw=same_cw, same_cwy=same_cwy, same_exact=same_exact, same_cent=same_cent, same_y=same_y,
             Phi4_kept=int(sum(1 for i in PHI4 if tuple(img[i]) in {tuple(R[j]) for j in PHI4})),
             sym_diff_arm_sets={p: (len(S[p]), len(S[p] & ARMSET[p])) for p in PRIMES})
    if full_detail:
        d.update(G=G, Gi=Gi, word=word, Wm=Wm, fv=fv, fnode=fnode, img=img, S=S, comp=comp, feel=feel, arm_nz=arm_nz, Whub=Whub)
    return d

t0 = time.time()
ALL = []
for bits_i in range(256):
    bits = tuple((bits_i >> k) & 1 for k in range(8))
    ALL.append(analyse_order(bits))
P("256 orders done", round(time.time() - t0, 1), "s")
OUTD["n_orders"] = len(ALL)
OUTD["all256_feel_equals_arm_weight_in_hub_frame"] = all(d["ok_feel_equals_armweight"] for d in ALL)
OUTD["all256_exact_rule"] = all(d["rule"] for d in ALL)
OUTD["all256_clock_sets_equal_g_preimage_of_arms"] = all(all(d["sets_ok"].values()) for d in ALL)
OUTD["g_length_hist"] = dict(sorted(Counter(d["wlen"] for d in ALL).items()))
OUTD["g_order_hist"] = dict(sorted(Counter(d["G_order"] for d in ALL).items()))
OUTD["g_involutions"] = sum(d["G_involution"] for d in ALL)
for k in ("same_col", "same_wk", "same_cw", "same_cwy", "same_exact", "same_cent", "same_y", "Phi4_kept"):
    vals = [d[k] for d in ALL]
    OUTD["labels_" + k] = dict(min=min(vals), max=max(vals), hist=dict(sorted(Counter(vals).items())))
P("all 256: feel == arm weight in hub frame:", OUTD["all256_feel_equals_arm_weight_in_hub_frame"], " exact rule:", OUTD["all256_exact_rule"], " V_p = g^-1(arm roots):", OUTD["all256_clock_sets_equal_g_preimage_of_arms"])
P("g length hist", OUTD["g_length_hist"], " order hist", OUTD["g_order_hist"], " involutions", OUTD["g_involutions"])
for k in ("same_col", "same_wk", "same_cw", "same_cwy", "same_exact", "same_cent", "same_y", "Phi4_kept"):
    P("labels", k, OUTD["labels_" + k]["min"], "..", OUTD["labels_" + k]["max"])

# ---- the project's order in detail
PROJ = (0, 0, 1, 1, 1, 1, 1, 1)
# find index with the same bits as run 1817's numbering '00111111'
D = analyse_order(PROJ, full_detail=True)
G, Gi, word = D["G"], D["Gi"], D["word"]
P("project's order: word length", D["wlen"], " order of g", D["G_order"], " involution", D["G_involution"], " trace", D["trace"])
OUTD["project"] = {k: v for k, v in D.items() if k in ("wlen", "G_order", "G_involution", "trace", "same_col", "same_wk", "same_cw", "same_cwy", "same_exact", "same_cent", "same_y", "Phi4_kept", "rule", "ok_feel_equals_armweight")}
OUTD["project"]["word"] = [int(x) + 1 for x in word]
OUTD["project"]["fnode"] = D["fnode"]
try:
    import sympy
    cp = sympy.Matrix(G.tolist()).charpoly().as_expr()
    x = sympy.Symbol("lambda")
    cpf = sympy.factor(cp)
    OUTD["project"]["charpoly_g"] = str(cpf); P("char poly of g:", cpf)
except Exception as e:
    P("sympy failed", e)
# g^-1 of the arms vs tower labels
S = D["S"]
for p in PRIMES:
    names = Counter(CLASS[ROOTS[i]] for i in S[p])
    P("g^-1(arm", p, ") roots (", len(S[p]), ") tower classes:", dict(names), " overlap with the tower arm", len(S[p] & ARMSET[p]))
OUTD["project"]["g_inv_arms_classes"] = {p: dict(Counter(CLASS[ROOTS[i]] for i in S[p])) for p in PRIMES}
# what g does to copies
img = D["img"]
RIDX = {tuple(R[i]): i for i in range(240)}
gmap = np.array([RIDX[tuple(img[i])] for i in range(240)])
cop_mat = {}
for i in (1, 2, 3, 4):
    row = {}
    for j in (1, 2, 3, 4):
        row[f"+{j}"] = int(len(set(gmap[COPYIDX[i]]) & set(COPYIDX[j])))
        row[f"-{j}"] = int(len(set(gmap[COPYIDX[i]]) & set(NEG[COPYIDX[j]])))
    cop_mat[i] = row
P("g(copy i) in copy j / minus copy j:", cop_mat)
OUTD["project"]["g_copies"] = cop_mat
P("g keeps tower SU(5)=Phi(nodes1..4): roots kept", D["Phi4_kept"], "of 20")
# g on the tower's directions
def cart_pairings(v): return [str(x) for x in [sum(F(int(c)) * 1 for c in [0])]]  # unused
gy = G @ y6 if y6 is not None else None
P("g(6Yv) pairings with nodes:", (CM @ gy).tolist(), " norm", int(gy @ CM @ gy), " h-level of 6Yv-image (pairing with omega_4-> coefficient hub):", int(gy[3]))
P("s_gamma g carries b to 6Y?")
bvec = lh.solve_cartan([F(x) for x in D["fnode"]])
b_i = np.array(icast(bvec))
P(b_i.tolist(), " |b|^2", int(b_i @ CM @ b_i), " G b = omega_4:", bool((G @ b_i == om_i).all()), " (s_gamma G) b = 6Yv:", bool(((sg @ G) @ b_i == y6).all()) if y6 is not None else None)
OUTD["project"]["b"] = b_i.tolist(); OUTD["project"]["Gb_is_omega4"] = bool((G @ b_i == om_i).all())
OUTD["project"]["sgG_b_is_6Y"] = bool(((sg @ G) @ b_i == y6).all()) if y6 is not None else None
P("b pairings with nodes (f of nodes):", D["fnode"])
# b on the A5 chain, arm pairings
bch = [int(sum(b_i[k] * 0 for k in range(8)))]
b_A5 = [int(ip(tuple(b_i), a)) for a in A5]
P("b pairings with A5 chain (5,6,7,8,closing):", b_A5, " with nodes 1,3 (colour):", D["fnode"][0], D["fnode"][2], " node 2:", D["fnode"][1], " hub:", D["fnode"][3])
OUTD["project"]["b_on_A5"] = b_A5
# compare: a shorter element? g is the unique shortest with g b = omega_4 (stabiliser W(L) of order 1440)
OUTD["project"]["stabiliser_order"] = 2 * 6 * 120
# minimality: length equals number of positive roots with f<0
pos = [i for i in range(240) if R[i].sum() > 0]
negcount = int(sum(1 for i in pos if D["fv"][i] < 0))
P("positive roots with f<0:", negcount, " = word length:", negcount == D["wlen"])
OUTD["project"]["positive_roots_f_negative"] = negcount

# ------------------------------------------------------------------ item 4: the nine
chain = [ONE(0), ONE(2), ONE(3), ONE(4), ONE(5), ONE(6), ONE(7), clos]     # nodes 1,3,4,5,6,7,8,closing
assert all(ip(chain[i], chain[j]) == (2 if i == j else (-1 if abs(i - j) == 1 else 0)) for i in range(8) for j in range(8))
eps = []
e1 = tuple(sum(F(9 - (i + 1), 9) * chain[i][c] for i in range(8)) for c in range(8))
eps.append(e1)
for k in range(8):
    eps.append(tuple(a - b for a, b in zip(eps[-1], chain[k])))
assert all(sum(eps[i][c] for i in range(9)) == 0 for c in range(8))
P("nine objects e_i (weights of the A8 on nodes 1,3,4,5,6,7,8,closing), pairings e_i.e_j:", {sv(ip(eps[0], eps[0])), sv(ip(eps[0], eps[1]))})
three = {}
for tr in itertools.combinations(range(9), 3):
    v = tuple(sum(eps[i][c] for i in tr) for c in range(8))
    ok = all(x.denominator == 1 for x in v) and icast(v) in e8.ROOTSET
    three[tr] = ok
P("all 84 triple sums are E8 roots:", all(three.values()))
OUTD["nine_triples_are_roots"] = all(three.values())
omv = om
xx = [ip(eps[i], omv) for i in range(9)]
P("omega_4 on the nine objects: x_i =", [sv(x) for x in xx])
OUTD["nine_omega4_x"] = [sv(x) for x in xx]
grp = lambda i: "A" if i < 3 else ("B" if i < 8 else "C")
types = defaultdict(list)
for i, j in itertools.permutations(range(9), 2):
    types[("e_i-e_j", grp(i) + grp(j))].append(xx[i] - xx[j])
for tr in three:
    ct = "".join(sorted(grp(i) for i in tr))
    types[("+(ei+ej+ek)", ct)].append(sum(xx[i] for i in tr))
    types[("-(ei+ej+ek)", ct)].append(-sum(xx[i] for i in tr))
tab = {}
tot = Counter()
for (kind, g_), vals in sorted(types.items()):
    c = Counter(vals)
    assert len(c) == 1
    (val, cnt), = c.items()
    tab[f"{kind} {g_}"] = (sv(val), cnt)
    tot[int(val)] += cnt
P("h by type (A = three colour objects, B = five, C = the ninth):")
for k, v in tab.items(): P("   ", k, v)
P("recovered histogram:", dict(sorted(tot.items())), " equals hub histogram:", dict(sorted(tot.items())) == hist)
OUTD["nine_h_table"] = tab; OUTD["nine_hist_recovered_equals_hub"] = dict(sorted(tot.items())) == hist
rvec = tuple(eps[0][c] + eps[1][c] + eps[2][c] for c in range(8))
P("r = e1+e2+e3 =", icast(rvec), "root:", icast(rvec) in e8.ROOTSET, " class", CLASS.get(icast(rvec)), " hub level", rvec[3], " <omega_4, r> =", ip(om, rvec))
OUTD["nine_r"] = icast(rvec); OUTD["nine_r_class"] = CLASS.get(icast(rvec)); OUTD["nine_r_hub_level"] = int(rvec[3])
dec = tuple(rvec[c] + 6 * eps[8][c] for c in range(8))
P("omega_4 == r + 6 e_9:", dec == tuple(om), "  (r = e1+e2+e3, a root; e_9 the ninth object)")
OUTD["omega4_equals_r_plus_6e9"] = dec == tuple(om)
# the 3+6 coweight
v36 = tuple(3 * x for x in rvec)
g36 = Counter(int(ip(a, v36)) for a in ROOTS)
P("3+6 split vector (2,2,2,-1^6) = 3 r: norm", ip(v36, v36), " grading histogram", dict(sorted(g36.items())), " <omega_4, 3r> =", ip(om, v36))
OUTD["split36_norm"] = sv(ip(v36, v36)); OUTD["split36_hist"] = dict(sorted(g36.items())); OUTD["split36_with_omega4"] = sv(ip(om, v36))
# A8 weights: omega_4 = varpi_3 - 6 varpi_8
pair_chain = [sv(ip(om, c)) for c in chain]
P("omega_4 pairings with the A8 simple roots:", pair_chain)
OUTD["omega4_on_A8_chain"] = pair_chain
rho = lh.solve_cartan([1] * 8)
P("<rho,omega_4> =", ip(rho, om), " <omega_4,omega_4> =", ip(om, om))
rhoA = tuple(sum(F(c) * eps[i][k] for i, c in enumerate([4, 3, 2, 1, 0, -1, -2, -3, -4])) for k in range(8))
P("rho_A8 = sum (4..-4) e_i; <rho_A8, omega_4> =", ip(rhoA, om), " <rho_A8, rho_A8> =", ip(rhoA, rhoA), " rho_E8 - rho_A8 pairings with chain:", [sv(ip(tuple(a - b for a, b in zip(rho, rhoA)), c)) for c in chain])
varpi8 = tuple(-eps[8][c] for c in range(8))
P("<rho_E8, varpi_8> =", ip(rho, varpi8), " <rho_A8, varpi_8> =", ip(rhoA, varpi8), " <varpi_8, omega_4> =", ip(varpi8, om), " <varpi_8,varpi_8> =", ip(varpi8, varpi8))
diff = tuple(a - b for a, b in zip(rho, rhoA))
P("rho_E8 - rho_A8 == -30 varpi_8 :", diff == tuple(-30 * x for x in varpi8))
OUTD["rho_E8_minus_rho_A8_is_minus30_varpi8"] = diff == tuple(-30 * x for x in varpi8)
OUTD["rho_A8_omega4"] = sv(ip(rhoA, om)); OUTD["rho_E8_omega4"] = sv(ip(rho, om)); OUTD["varpi8_omega4"] = sv(ip(varpi8, om))
OUTD["norms"] = dict(om_om=sv(ip(om, om)), rho_om=sv(ip(rho, om)))
# 2/9 statements
sh = {}
for k in (1, 2, 3, 4):
    xk = [F(9 - k)] * k + [F(-k)] * (9 - k)
    nrm = sum(a * a for a in xk) / 81 * 9 if False else None
P("A8 fundamental coweight varpi_k: <w,w> = k(9-k)/9, <rho_A8,w> = k(9-k)/2, ratio 2/9 (by hand, textbook)")
# ------------------------------------------------------------------ item 5: the row continued
E0 = tuple(tau8[1][c] - (1 if c == 5 else 0) for c in range(8))
Em1 = tuple(E0[c] - (1 if c == 4 else 0) for c in range(8))
tt = [tau8[j] for j in (1, 2, 3, 4)]
gram = {"E0.E0": ip(E0, E0), "E0.tau": [ip(E0, t) for t in tt], "Em1.Em1": ip(Em1, Em1), "Em1.E0": ip(Em1, E0), "Em1.tau": [ip(Em1, t) for t in tt],
        "alpha5.tau": [ip(ONE(4), t) for t in tt], "alpha5.E0": ip(ONE(4), E0), "alpha6.tau": [ip(ONE(5), t) for t in tt]}
P("Gram:", {k: (sv(v) if not isinstance(v, list) else [sv(x) for x in v]) for k, v in gram.items()})
OUTD["row_gram"] = {k: (sv(v) if not isinstance(v, list) else [sv(x) for x in v]) for k, v in gram.items()}
OUTD["E0_pairings_with_nodes"] = [sv(ip(E0, ONE(i))) for i in range(8)]
OUTD["E0_with_labels"] = {nm: sv(ip(E0, vec)) for nm, vec in (("Y", Yv), ("Q", lh.Qv), ("T3", lh.T3v), ("BL", lh.BLv), ("N1", lh.N1), ("N3", lh.N3), ("N2", lh.N2))}
P("E0 pairings with the nodes:", OUTD["E0_pairings_with_nodes"], " with labels:", OUTD["E0_with_labels"])
# readings of the members on E0 and on E_{-1}
rd = defaultdict(lambda: defaultdict(set)); rdm = defaultdict(lambda: defaultdict(set))
for v, (nm, cp) in lh.NAME_MAP.items():
    if cp > 0:
        rd[nm][cp].add(sv(ip(v, E0))); rdm[nm][cp].add(sv(ip(v, Em1)))
P("reading of the sixteen's members on E0 (copy: values):")
OUTD["E0_readings"] = {}
for nm in ("u", "u^c", "d", "d^c", "nu", "nu^c", "e", "e^c"):
    P("   ", nm, {cp: sorted(rd[nm][cp]) for cp in (1, 2, 3, 4)})
    OUTD["E0_readings"][nm] = {cp: sorted(rd[nm][cp]) for cp in (1, 2, 3, 4)}
P("reading on E_{-1} (not a unit vector):")
for nm in ("u", "d", "nu", "e"):
    P("   ", nm, {cp: sorted(rdm[nm][cp]) for cp in (1, 2, 3, 4)})
# are E0 readings copy-independent?
OUTD["E0_same_on_all_copies"] = all(len({tuple(sorted(rd[nm][cp])) for cp in (1, 2, 3, 4)}) == 1 for nm in rd)
P("E0's reading is the same on all four copies:", OUTD["E0_same_on_all_copies"])
# E0 as a combination of the tower's directions
try:
    import sympy
    cand = [("Y", lh.Yv), ("T3", lh.T3v), ("BL", lh.BLv), ("N1", lh.N1), ("N3", lh.N3), ("N2", lh.N2), ("Q", lh.Qv)]
    Mx = sympy.Matrix([[sympy.Rational(x.numerator, x.denominator) for x in v] for _, v in cand]).T
    bvv = sympy.Matrix([sympy.Rational(x.numerator, x.denominator) if isinstance(x, F) else sympy.Rational(x) for x in E0])
    sol = Mx.gauss_jordan_solve(bvv)
    P("E0 in the span of Y, T3, B-L, N1, N3, N2, Q:", sol[0].T)
    OUTD["E0_in_span"] = str(sol[0].T)
except Exception as e:
    P("E0 not in span of tower directions (or solver):", type(e).__name__, str(e)[:100])
    OUTD["E0_in_span"] = "no"
# the long arm's five objects: weights of A4 (nodes 5..8) up to a common shift
chain4 = [ONE(4), ONE(5), ONE(6), ONE(7)]
E5 = [Em1, E0, tau8[1], tau8[2], tau8[3]]
diffs = [tuple(a - b for a, b in zip(E5[k], E5[k + 1])) for k in range(4)]
P("E_{-1}-E_0, E_0-E_1, E_1-E_2, E_2-E_3 = -alpha5, -alpha6, -alpha7, -alpha8:", [d == tuple(-x for x in chain4[k]) for k, d in enumerate(diffs)])
E5 = [tuple(F(x) for x in v) for v in E5]
mean = tuple(sum(E5[a][c] for a in range(5)) / 5 for c in range(8))
# component of the mean orthogonal to the arm's span (nodes 5..8)
def proj_onto_span(vec, basis):
    n = len(basis)
    Gm = [[ip(a, b) for b in basis] for a in basis]
    rhs = [ip(vec, a) for a in basis]
    inv = lh.inv_mat_exact(Gm)
    coef = [sum(F(inv[i][j]) * rhs[j] for j in range(n)) for i in range(n)]
    return tuple(sum(coef[i] * basis[i][c] for i in range(n)) for c in range(8))
u_arm = proj_onto_span(mean, chain4)
z_perp = tuple(m - u for m, u in zip(mean, u_arm))
P("mean of the five E's: |mean|^2 =", ip(mean, mean), " arm part |u|^2 =", ip(u_arm, u_arm), " orthogonal part |z|^2 =", ip(z_perp, z_perp))
OUTD["five_mean_norm"] = sv(ip(mean, mean)); OUTD["five_z_norm"] = sv(ip(z_perp, z_perp))
# orthonormal five objects D_a = E_a - u (remove the arm part of the mean): Gram
Dd = [tuple(a - u for a, u in zip(E, u_arm)) for E in E5]
gD = [[sv(ip(a, b)) for b in Dd] for a in Dd]
P("Gram of D_a = E_a - (arm part of mean):", gD)
OUTD["five_gram_D"] = gD
# does the arm's Coxeter element permute the E's?  (s5 s6 s7 s8)
def refl_vec(root, v):
    c = ip(v, root)
    return tuple(a - c * r for a, r in zip(v, root))
for nm, order_ in (("s5 s6 s7 s8", (3, 2, 1, 0)), ):
    pass
act = {}
for k, node in enumerate([4, 5, 6, 7]):
    act[node + 1] = [E5.index(refl_vec(ONE(node), E)) if refl_vec(ONE(node), E) in E5 else None for E in E5]
P("reflection of node k on the five E's (index in (E-1,E0,E1,E2,E3) or None if it leaves the set):", act)
OUTD["five_reflections"] = {k: v for k, v in act.items()}

# ---- extra checks
E0f = tuple(F(x) for x in E0)
chk = tuple((F(1, 2) * (y + t) - bl) for y, t, bl in zip(lh.Yv, lh.T3v, lh.BLv))
P("E0 == (1/2)(Y + T3) - BL :", chk == E0f)
OUTD["E0_equals_half_Y_plus_T3_minus_BL"] = chk == E0f
P("u (arm part of the mean) in root coordinates:", [sv(x) for x in u_arm], " pairings with nodes 5..8:", [sv(ip(u_arm, ONE(i))) for i in range(4, 8)])
P("z (orthogonal part) pairings with nodes 1..8:", [sv(ip(z_perp, ONE(i))) for i in range(8)], " <z,Y> =", sv(ip(z_perp, lh.Yv)), " <z,omega4> =", sv(ip(z_perp, om)))
OUTD["five_u"] = [sv(x) for x in u_arm]; OUTD["five_u_pairings"] = [sv(ip(u_arm, ONE(i))) for i in range(4, 8)]
OUTD["five_z_pairings"] = [sv(ip(z_perp, ONE(i))) for i in range(8)]
OUTD["five_gram_D_exact"] = [[sv(ip(a, b)) for b in Dd] for a in Dd]
P("Gram of D_a exact:", OUTD["five_gram_D_exact"])
# the objects of the A8 vs D
D5 = Dd
cons = [tuple(eps[3 + i][c] + D5[i][c] for c in range(8)) for i in range(5)]       # eps_4.. = -(D_{-1}..D_3) + k ?
P("eps_(4+i) + D_(i-1) common over i (so the A8's five are minus the D's up to a shift):", len(set(cons)) == 1)
cons2 = [tuple(eps[3 + i][c] - D5[i][c] for c in range(8)) for i in range(5)]
k0 = cons[0]
P('common vector k (eps_(4+i) + D_(i-1)): |k|^2 =', sv(ip(k0, k0)), ' pairings with nodes', [sv(ip(k0, ONE(i))) for i in range(8)], ' k vs 6 e9 / r:', sv(ip(k0, rvec)))
OUTD['eps_D_k_norm'] = sv(ip(k0, k0)); OUTD['eps_D_k_pairings'] = [sv(ip(k0, ONE(i))) for i in range(8)]
OUTD["eps_vs_D_shift_common_minus"] = len(set(cons)) == 1; OUTD["eps_vs_D_shift_common_plus"] = len(set(cons2)) == 1
# cycle type of the arm's Coxeter element on the D's
def perm_of(M, objs):
    out = []
    for o in objs:
        v = tuple(sum(F(int(M[i][j])) * o[j] for j in range(8)) for i in range(8))
        out.append(objs.index(v) if v in objs else None)
    return out
Mrefl = {k: refl_mat(np.array(ONE(k - 1))) for k in (5, 6, 7, 8)}
for nm, seq in (("s5 s6 s7 s8", (5, 6, 7, 8)), ("s8 s7 s6 s5", (8, 7, 6, 5))):
    M = I8.copy()
    for k in seq: M = Mrefl[k] @ M
    pm = perm_of(M, D5)
    P("Coxeter element", nm, "acts on D(-1,0,1,2,3) as permutation", pm)
    OUTD["D_perm_" + nm.replace(" ", "")] = pm
P("reflections of nodes 5..8 on the D's:", {k: perm_of(Mrefl[k], D5) for k in Mrefl})
# g: -1 eigenspace roots, length of s_gamma g
Gm = D["G"]
minus = [i for i in range(240) if tuple(img[i]) == tuple(-R[i])]
P("project's g: roots with g a = -a:", len(minus))
OUTD["project"]["g_minus_roots"] = len(minus)
SG = sg @ Gm
posneg = int(sum(1 for i in pos if SG[:, :] is not None and (np.array(R[i]) @ SG.T)[0:8].sum() < 0))
P("length of s_gamma g (positive roots made negative):", posneg)
OUTD["project"]["len_sgamma_g"] = posneg
for k in ("same_exact", "same_cw", "same_y", "same_cwy"):
    P("project's order", k, D[k])
OUTD["project"]["labels_same"] = {k: D[k] for k in ("same_col", "same_wk", "same_cw", "same_y", "same_cwy", "same_exact")}

OUTD["time_s"] = round(time.time() - T0, 1)
json.dump(OUTD, open(os.path.join(HERE, "results.json"), "w"), indent=1, default=str)
P("done", OUTD["time_s"], "s")
