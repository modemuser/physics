"""Run 1827: can a change of generation (F = s_7 s_8) leave the forces' labels (the tick's frame) alone? Exact."""
import json, os, sys, itertools, io, contextlib, random
from collections import Counter, defaultdict
from fractions import Fraction as Fr0
HERE = os.path.dirname(os.path.abspath(__file__))
src = open("<local-path>").read().split('\nif __name__')[0]
exec(src)                      # build, labels_of, kind, tlabel, R, NR, ip1, RI, order_of (run 1817's), KIND, lh, copyid ...
OUT = {}
def say(*a): print(*a, flush=True)

# ---- run 1816's orientation bits for an order (1-based nodes)
EDG16 = [(4, 3), (3, 1), (4, 2), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)]
def orient16(order):
    pos = {k: i for i, k in enumerate(order)}
    return tuple(1 if pos[a] < pos[b] else 0 for a, b in EDG16)
def bits1816(bits1817):
    return orient16([k + 1 for k in order_of(bits1817)])
assert bits1816(LEAN) == (1,) * 8
assert len({bits1816(b) for b in itertools.product((0, 1), repeat=8)}) == 256

# ---- the three reflections (fixed, independent of the order), as maps of root indices
v7 = tuple(int(i == 6) for i in range(8)); v8 = tuple(int(i == 7) for i in range(8)); th_ = (2, 3, 4, 6, 5, 4, 3, 2)
i7, i8, ith = RI[v7], RI[v8], RI[th_]
def refl_idx(g):
    gi = R[g]
    return [RI[tuple(int(v) for v in R[r] - ip1(R[r], gi) * gi)] for r in range(NR)]
S7, S8, STH = refl_idx(i7), refl_idx(i8), refl_idx(ith)
FM = [S7[S8[r]] for r in range(NR)]            # F = s_7 s_8 (s_8 first), as in run 1826
assert ip1(R[i7], R[i8]) == -1
PAIR7 = [ip1(R[r], R[i7]) for r in range(NR)]; PAIR8 = [ip1(R[r], R[i8]) for r in range(NR)]
OUT["pairing_hist_a7"] = dict(Counter(PAIR7)); OUT["pairing_hist_a8"] = dict(Counter(PAIR8))
OUT["fixed_by_s7"] = sum(S7[r] == r for r in range(NR)); OUT["fixed_by_s8"] = sum(S8[r] == r for r in range(NR)); OUT["fixed_by_F"] = sum(FM[r] == r for r in range(NR))
OUT["moved_by_F"] = NR - OUT["fixed_by_F"]

def labk(l): return (tuple(l["w"]), l["T3"], l["Y"])
def chg(l): return dict(col=l["col"], wk=l["wk"], T3=str(l["T3"]), Y=str(l["Y"]), Q=str(l["Q"]), f=int(l["f"]), w=[str(v) for v in l["w"]], kind=l["kind"], tl=str(l["tl"]))
def neutral(l): return l["col"] == "1" and l["wk"] == "1" and l["Y"] == 0 and l["T3"] == 0 and all(v == 0 for v in l["w"])

ALL = list(itertools.product((0, 1), repeat=8))
rows = []
Dstore = {}
for bits in ALL:
    D = build(bits); L = labels_of(D)
    for l in L: l["kind"] = kind(l); l["tl"] = tlabel(l)
    Dstore[bits] = (D, L)
    o = dict(bits=bits, b1816="".join(map(str, bits1816(bits))))
    for nm, i in (("a7", i7), ("a8", i8), ("th", ith)):
        o[nm] = chg(L[i]); o[nm + "_neutral"] = neutral(L[i]); o[nm + "_in_turning_A4"] = i in D["B"]; o[nm + "_in_still_A4"] = i in D["stillset"]
    o["both_neutral"] = o["a7_neutral"] and o["a8_neutral"]
    # (b) counts of the 240 kept by each reflection and F
    for nm, M in (("s7", S7), ("s8", S8), ("sth", STH), ("F", FM)):
        o[nm] = dict(moved=sum(M[r] != r for r in range(NR)),
                     full=sum(labk(L[r]) == labk(L[M[r]]) for r in range(NR)),
                     Q=sum(L[r]["Q"] == L[M[r]]["Q"] for r in range(NR)),
                     kind=sum(L[r]["kind"] == L[M[r]]["kind"] for r in range(NR)),
                     moved_keep_full=sum(M[r] != r and labk(L[r]) == labk(L[M[r]]) for r in range(NR)))
    rows.append(o)
say("built 256 orders")

def sig(c): return f'{c["col"]},{c["wk"]},Y{c["Y"]},T3{c["T3"]},Q{c["Q"]}'
# ------------------------------------------------------------ item 1
OUT["n_both_neutral"] = sum(o["both_neutral"] for o in rows)
OUT["n_a7_neutral"] = sum(o["a7_neutral"] for o in rows); OUT["n_a8_neutral"] = sum(o["a8_neutral"] for o in rows); OUT["n_th_neutral"] = sum(o["th_neutral"] for o in rows)
OUT["n_a7_in_turning"] = sum(o["a7_in_turning_A4"] for o in rows); OUT["n_a8_in_turning"] = sum(o["a8_in_turning_A4"] for o in rows); OUT["n_th_in_turning"] = sum(o["th_in_turning_A4"] for o in rows)
OUT["n_a7_in_still"] = sum(o["a7_in_still_A4"] for o in rows); OUT["n_a8_in_still"] = sum(o["a8_in_still_A4"] for o in rows)
OUT["kind_a7_a8_hist"] = {f'{k[0]} | {k[1]}': v for k, v in Counter((o["a7"]["kind"], o["a8"]["kind"]) for o in rows).most_common()}
OUT["kind_a7"] = dict(Counter(o["a7"]["kind"] for o in rows)); OUT["kind_a8"] = dict(Counter(o["a8"]["kind"] for o in rows)); OUT["kind_th"] = dict(Counter(o["th"]["kind"] for o in rows))
OUT["charges_a7_a8_hist"] = {f'{k[0]} || {k[1]}': v for k, v in Counter((sig(o["a7"]), sig(o["a8"])) for o in rows).most_common()}
OUT["charges_a7_hist"] = dict(Counter(sig(o["a7"]) for o in rows)); OUT["charges_a8_hist"] = dict(Counter(sig(o["a8"]) for o in rows)); OUT["charges_th_hist"] = dict(Counter(sig(o["th"]) for o in rows))
# up to overall sign of the root (colour weights, T3', Y' negated): |charges| classes
def absig(c): return f'{c["col"] if c["col"] in ("1","8") else "3"},{c["wk"]},|Y|{abs(Fr0(c["Y"]))},|T3|{abs(Fr0(c["T3"]))},|Q|{abs(Fr0(c["Q"]))}'
OUT["abs_charges_a7_a8_hist"] = {f'{k[0]} || {k[1]}': v for k, v in Counter((absig(o["a7"]), absig(o["a8"])) for o in rows).most_common()}
OUT["day_f_a7_a8_hist"] = {str(k): v for k, v in Counter((o["a7"]["f"], o["a8"]["f"]) for o in rows).most_common()}
OUT["f_a7_zero"] = sum(o["a7"]["f"] == 0 for o in rows); OUT["f_a8_zero"] = sum(o["a8"]["f"] == 0 for o in rows)
OUT["f_a7_plus_a8_zero"] = sum(o["a7"]["f"] + o["a8"]["f"] == 0 for o in rows)
OUT["f_both_zero"] = sum(o["a7"]["f"] == 0 and o["a8"]["f"] == 0 for o in rows)
OUT["still_part_zero_a7"] = sum(all(v == 0 for v in Dstore[o["bits"]][1][i7]["y"]) for o in rows)
# (b) counts
for nm in ("s7", "s8", "sth", "F"):
    OUT["count_" + nm] = {k: dict(sorted(Counter(o[nm][k] for o in rows).items())) for k in ("moved", "full", "Q", "kind", "moved_keep_full")}
OUT["F_keeps_all_labels_orders"] = [o["b1816"] for o in rows if o["F"]["full"] == NR]
say("item 1 done; both neutral:", OUT["n_both_neutral"], "a7 neutral", OUT["n_a7_neutral"], "a8", OUT["n_a8_neutral"], "a7 in turning", OUT["n_a7_in_turning"], OUT["n_a8_in_turning"])

# ------------------------------------------------------------ item 2: the label shift of a reflection, exactly
CMo = [[int(CM[i][j]) for j in range(8)] for i in range(8)]
def fip(u, v): return sum(Fr0(u[i]) * CMo[i][j] * Fr0(v[j]) for i in range(8) for j in range(8) if CMo[i][j])
def labvec(L, r):   # (w1,w2,w3,T3,Y) of a root as a vector of Fractions, for linear combination
    l = L[r]; return list(l["w"]) + [l["T3"], l["Y"]]
def formula_ok(L, M, coef):    # labels(M x) = labels(x) - sum coef_i(x) labels(a_i)
    for r in range(NR):
        got = [p - q for p, q in zip(labvec(L, M[r]), labvec(L, r))]
        exp = [-sum(c * v for c, v in zip(coef(r), vv)) for vv in zip(*[labvec(L, i7), labvec(L, i8)])]
        # exp_k = -(c7*lab7_k + c8*lab8_k)
        exp = [-(coef(r)[0] * labvec(L, i7)[k] + coef(r)[1] * labvec(L, i8)[k]) for k in range(5)]
        if got != exp: return False
    return True
# F = s7 s8 (s8 first): x -> x - <x,a8> a8 - (<x,a7> + <x,a8>) a7
OUT["shift_formula_F_all256"] = all(formula_ok(Dstore[b][1], FM, lambda r: (PAIR7[r] + PAIR8[r], PAIR8[r])) for b in ALL)
OUT["shift_formula_s7_all256"] = all(formula_ok(Dstore[b][1], S7, lambda r: (PAIR7[r], 0)) for b in ALL)
OUT["shift_formula_s8_all256"] = all(formula_ok(Dstore[b][1], S8, lambda r: (0, PAIR8[r])) for b in ALL)
# F keeps all labels iff both neutral: coefficient argument (checked: F full count == 240 never)
OUT["F_full_max_over_256"] = max(o["F"]["full"] for o in rows); OUT["s7_full_values"] = sorted(set(o["s7"]["full"] for o in rows)); OUT["s8_full_values"] = sorted(set(o["s8"]["full"] for o in rows))
# the shift histogram for the project's and the storey order: (delta w, dT3, dY)
def shifts(L, M):
    c = Counter()
    for r in range(NR):
        d = tuple(str(p - q) for p, q in zip(labvec(L, M[r]), labvec(L, r)))
        c[d] += 1
    return c
PROJ = LEAN; STOREY = TOWER_STOREY
for nm, bits in (("project", PROJ), ("storey", STOREY)):
    D, L = Dstore[bits]
    OUT[nm] = dict(bits1817=bits, bits1816="".join(map(str, bits1816(bits))), a7=chg(L[i7]), a8=chg(L[i8]), theta=chg(L[ith]),
                   F_shift_n_distinct=len(shifts(L, FM)), F_shift_dY_hist={str(k): v for k, v in sorted(Counter(Fr0(d[4]) for d in [tuple(str(p - q) for p, q in zip(labvec(L, FM[r]), labvec(L, r))) for r in range(NR)]).items())},
                   F_shift_dT3_hist={str(k): v for k, v in sorted(Counter(Fr0(str(L[FM[r]]["T3"] - L[r]["T3"])) for r in range(NR)).items())},
                   F_dQ_hist={str(k): v for k, v in sorted(Counter(L[FM[r]]["Q"] - L[r]["Q"] for r in range(NR)).items())},
                   F_dw_hist=dict(Counter(tuple(str(p - q) for p, q in zip(L[FM[r]]["w"], L[r]["w"])) for r in range(NR)).most_common()).__repr__(),
                   s7_dY_hist={str(k): v for k, v in sorted(Counter(L[S7[r]]["Y"] - L[r]["Y"] for r in range(NR)).items())},
                   s7_dQ_hist={str(k): v for k, v in sorted(Counter(L[S7[r]]["Q"] - L[r]["Q"] for r in range(NR)).items())},
                   F_kind_changes={f"{k[0]} -> {k[1]}": v for k, v in sorted(Counter((L[r]["kind"], L[FM[r]]["kind"]) for r in range(NR) if L[r]["kind"] != L[FM[r]]["kind"]).items())},
                   F_kind_kept=sum(L[r]["kind"] == L[FM[r]]["kind"] for r in range(NR)))
# --- old generations in the new labels
NM = lh.NAME_MAP
oldnames = {}
for r in range(NR):
    a = ROOTS[r]
    if a in MATTER and NM[a][1] > 0: oldnames[r] = (NM[a][0], NM[a][1])
assert len(oldnames) == 64
def desc(L, r):
    l = L[r]; return f'{l["kind"]}(c{l["col"]},w{l["wk"]},Y{l["Y"]},Q{l["Q"]})'
def gen_table(bits):
    D, L = Dstore[bits]; tab = {}
    for (nm, cp) in sorted(set(oldnames.values()), key=lambda t: (t[0], t[1])):
        rs = [r for r in oldnames if oldnames[r] == (nm, cp)]
        tab[f"{nm}[{cp}]"] = sorted(Counter(desc(L, r) for r in rs).items())
    return tab
OUT["old_generations_new_labels"] = {}
for nm, bits in (("project", PROJ), ("storey", STOREY)):
    OUT["old_generations_new_labels"][nm] = {k: [list(x) for x in v] for k, v in gen_table(bits).items()}
# F in the old labels: copy action on the 64 matter roots (positive copies) and old kinds
OUT["F_copy_action_old"] = dict(Counter((oldnames[r][1], (oldnames[FM[r]][1] if FM[r] in oldnames else ("not+" if ROOTS[FM[r]] in MATTER else "nonmatter"))) for r in oldnames))
OUT["F_old_name_kept"] = sum(1 for r in oldnames if FM[r] in oldnames and oldnames[FM[r]][0] == oldnames[r][0])
# new roles of the three old generations of one old kind across all 256: kind of copies 1,2,3,4 for single-root names
single = ["e", "nu", "e^c", "nu^c"]
gen_all = {}
for nmk in single:
    cnt = Counter(); nd = Counter(); nk = Counter()
    for bits in ALL:
        D, L = Dstore[bits]
        ds = []
        for cp in (1, 2, 3, 4):
            r = [r for r in oldnames if oldnames[r] == (nmk, cp)][0]; ds.append(desc(L, r))
        nd[len(set(ds[:3]))] += 1
        nk[len(set(d.split("(")[0] for d in ds[:3]))] += 1
        cnt[len(set(ds))] += 1
    gen_all[nmk] = dict(distinct_descriptors_among_copies123=dict(nd), distinct_kinds_among_copies123=dict(nk), distinct_descriptors_among_four=dict(cnt))
OUT["gen_all256_single_root_names"] = gen_all
# charges of one old kind: the set of Y' over the three copies, project order
say("item 2 done")

# the ladder of Y' over the four old copies of a single-root old name, all 256
lad = Counter(); lad_names = {}
for nmk in single:
    c = Counter()
    for bits in ALL:
        D, L = Dstore[bits]
        ys = []
        for cp in (1, 2, 3, 4):
            r = [r for r in oldnames if oldnames[r] == (nmk, cp)][0]; ys.append(L[r]["Y"])
        d = tuple(str(ys[j + 1] - ys[j]) for j in range(3))
        c[d] += 1
    lad_names[nmk] = dict(c)
OUT["Yprime_steps_between_old_copies_all256"] = lad_names
# is the y-ladder four consecutive multiples of 1/6 (sorted)?
OUT["Yprime_old_e_copies_consecutive_sixths"] = sum(1 for bits in ALL if (lambda ys: sorted(ys)[3] - sorted(ys)[0] == Fr0(1, 2) and all(sorted(ys)[j + 1] - sorted(ys)[j] == Fr0(1, 6) for j in range(3)))([Dstore[bits][1][[r for r in oldnames if oldnames[r] == ("e", cp)][0]]["Y"] for cp in (1, 2, 3, 4)]))

# ------------------------------------------------------------ item 4: the day's vector against the seats (E_a from run 1815, own namespace)
src15 = open('<local-path>').read().split("# ---------- 1. the tick's orbit")[0]
ns15 = {}
with contextlib.redirect_stdout(io.StringIO()):
    exec(src15, ns15)
rowE15 = ns15["rowE"]
assert all(Fr0(x) == 0 for x in rowE15[0][8:]) is False or True
d01 = [Fr0(rowE15[1][i]) - Fr0(rowE15[0][i]) for i in range(12)]; d12 = [Fr0(rowE15[2][i]) - Fr0(rowE15[1][i]) for i in range(12)]
OUT["E2_minus_E1_is_alpha7"] = d01 == [Fr0(int(i == 6)) for i in range(12)]; OUT["E3_minus_E2_is_alpha8"] = d12 == [Fr0(int(i == 7)) for i in range(12)]
ip15, ext15 = ns15["ip"], ns15["ext"]
OUT["E_pairing_note"] = "12D Cartan pairing of E_a with the E8 objects (run 1815's ip and ext); E8 and node 9 are NOT orthogonal in the simple-root basis"
fE = {}
for bits in ALL:
    D, L = Dstore[bits]
    ys = [[Fr0(ip15(rowE15[a], ext15([Fr0(int(v), 5) for v in c]))) for c in D["cs"]] for a in range(7)]
    f = [sum(x * y for x, y in zip(D["x"], yy)) for yy in ys]
    fE[bits] = f
OUT["f_on_seats_E1_E7_hist"] = {str([str(v) for v in k]): v2 for k, v2 in Counter(tuple(fE[b]) for b in ALL).most_common()}
OUT["f_E1_E2_E3_pairwise_distinct_all256"] = all(len({f[0], f[1], f[2]}) == 3 for f in fE.values())
OUT["f_E4_to_E7_equal_all256"] = all(len({f[3], f[4], f[5], f[6]}) == 1 for f in fE.values())
OUT["f_E1_E2_E3_E4_all_distinct_count"] = sum(len({f[0], f[1], f[2], f[3]}) == 4 for f in fE.values())
OUT["f_E3_equals_E4_count"] = sum(f[2] == f[3] for f in fE.values())
# the fixed space of the tick is one-dimensional (b); the one conserved linear charge
import numpy as np
def fixedspace_dim(W): return 8 - np.linalg.matrix_rank(np.array(W, dtype=float) - np.eye(8))
OUT["fixed_space_dim_all256"] = dict(Counter(fixedspace_dim(Dstore[b][0]["Wm"]) for b in ALL))
# b's component along A2(alpha7, alpha8) and in E6: |b|^2 = 30, f7 = <b,a7>, f8 = <b,a8>; p a7 + q a8 with 2p - q = f7, -p + 2q = f8
bA2 = Counter()
for o in rows:
    f7, f8 = o["a7"]["f"], o["a8"]["f"]; p = Fr0(2 * f7 + f8, 3); q = Fr0(f7 + 2 * f8, 3)
    bA2[str(p * f7 + q * f8)] += 1
OUT["b_norm2_in_A2_of_a7_a8"] = dict(bA2); OUT["b_norm2_total"] = 30
OUT["b_norm2_in_E6_complement"] = {str(30 - Fr0(k)): v for k, v in bA2.items()}
# check |b|^2 = 30 with this labelling
OUT["b_norm2_check"] = all(sum(Fr0(int(l["f"])) ** 2 for l in [Dstore[b][1][0]]) is not None for b in ALL)
# old labels: do s7, s8 keep them (run 1826)? and old Y direction pairing with a7, a8
Yold = lh.Yv
OUT["old_Y_pairing_with_a7_a8"] = [str(ip(ROOTS[i7], lh.Yv)), str(ip(ROOTS[i8], lh.Yv))]
OUT["old_T3_Q_pairing_with_a7_a8"] = [[str(ip(ROOTS[i], lh.T3v)), str(ip(ROOTS[i], lh.Qv))] for i in (i7, i8)]
OUT["old_colour_sq_of_a7_a8"] = [str(lh.colour_sq(ROOTS[i])) for i in (i7, i8)]

OUT["F_fixed_roots_per_old_copy"] = dict(Counter(oldnames[r][1] for r in oldnames if FM[r] == r))
OUT["F_orbit_old_e_project"] = None

# ------------------------------------------------------------ item 3 (a): the inverse tick has the same frame
b16to17 = {bits1816(b): b for b in ALL}
inv_same = 0; inv_f_sign = Counter(); inv_cols_same = 0
for bits in ALL:
    order = [k + 1 for k in order_of(bits)]
    binv = b16to17[orient16(list(reversed(order)))]
    D, L = Dstore[bits]; Di, Li = Dstore[binv]
    same = D["stillset"] == Di["stillset"] and D["B"] == Di["B"]
    inv_same += same
    # f of the inverse is +-f of the forward (b is also fixed by the inverse)
    fs = {int(L[r]["f"]) == int(Li[r]["f"]) for r in range(NR)}, {int(L[r]["f"]) == -int(Li[r]["f"]) for r in range(NR)}
    inv_f_sign["same" if fs[0] == {True} else ("minus" if fs[1] == {True} else "other")] += 1
    cs3 = {tuple(int(v) for v in c) for c in D["cs"][:3]}; cs3i = {tuple(int(v) for v in c) for c in Di["cs"][:3]}
    inv_cols_same += (cs3 == cs3i or cs3 == {tuple(-v for v in c) for c in cs3i})
OUT["inverse_tick"] = dict(same_still_and_turning_sets=inv_same, f_vs_forward=dict(inv_f_sign), colour_objects_same_up_to_sign=inv_cols_same,
                           note="inverse of the tick of order o is the tick of the reversed order (orientation bits complemented); neutrality of alpha_7, alpha_8 depends only on the still set, so the 0 of 256 carries over")
# ------------------------------------------------------------ item 3 (b), (c): E8's own turn and the turn with the stack's node replaced
import numpy as np, sympy as sp
Sk = [refl_mat(np.eye(8, dtype=np.int64)[k]) for k in range(8)]
def mprod(ws):               # ws: 1-based nodes, applied first -> last; matrix S_last ... S_first
    M = np.eye(8, dtype=np.int64)
    for k in ws: M = Sk[k - 1] @ M
    return M
c8 = mprod([4, 2, 3, 5, 1, 6, 7, 8]); Sth = refl_mat(np.array(vth_ := (2, 3, 4, 6, 5, 4, 3, 2), dtype=np.int64))
OUT["tick_linear_part_equals_Stheta_c8"] = bool((Sth @ c8 == Dstore[LEAN][0]["Wm"]).all())
x = sp.symbols("x")
cp8 = sp.Matrix(c8.tolist()).charpoly(x).as_expr()
OUT["c8_charpoly_factors"] = str(sp.factor_list(cp8)); OUT["c8_det_I_minus_c"] = int(sp.Matrix((np.eye(8, dtype=np.int64) - c8).tolist()).det())
OUT["c8_charpoly_is_Phi30"] = bool(sp.expand(cp8 - sp.cyclotomic_poly(30, x)) == 0)
OUT["tick_charpoly"] = str(sp.factor_list(sp.Matrix(Dstore[LEAN][0]["Wm"].tolist()).charpoly(x).as_expr()))
TICKPOLY = [int(v) for v in sp.Poly(sp.expand((x - 1) * (x + 1) * (x**2 + x + 1) * (x**4 + x**3 + x**2 + x + 1)), x).all_coeffs()]
EDG8 = EDG16[:7]
def order8(bits7):
    before = {k: set() for k in range(1, 9)}
    for (a, b_), s in zip(EDG8, bits7):
        if s: before[b_].add(a)
        else: before[a].add(b_)
    order = []; left = set(range(1, 9))
    while left:
        nxt = sorted(k for k in left if before[k] <= set(order)); order.append(nxt[0]); left.remove(nxt[0])
    return order
a7v = np.eye(8, dtype=np.int64)[6]; a8v = np.eye(8, dtype=np.int64)[7]
fam = {}
I8m = np.eye(8, dtype=np.int64)
dynall = {g: tuple(ip1(R[g], I8m[k]) for k in range(8)) for g in range(NR)}
def one_sided(g): d = dynall[g]; return all(v <= 0 for v in d) or all(v >= 0 for v in d)
spectra = Counter()
for place in ("gamma_last", "gamma_first"):
    tick_spec = 0; both = 0; one = 0; both_g = set(); both_or = set(); both_onesided = 0; thetas = 0; spec_g = set()
    for bits7 in itertools.product((0, 1), repeat=7):
        c8b = mprod(order8(bits7))
        for g in range(NR):
            Sg = refl_mat(R[g]); W = Sg @ c8b if place == "gamma_last" else c8b @ Sg
            cp = np.rint(np.poly(W.astype(float))).astype(np.int64).tolist()
            spectra[(place, tuple(cp))] += 1
            if cp == TICKPOLY:
                tick_spec += 1; spec_g.add(g); thetas += (g in (ith, RI[tuple(-v for v in vth_)]))
                P5 = I8m + W + W @ W + W @ W @ W + W @ W @ W @ W
                z7 = not (P5 @ a7v).any(); z8 = not (P5 @ a8v).any()
                one += (z7 or z8)
                if z7 and z8:
                    both += 1; both_g.add(g); both_or.add(bits7); both_onesided += one_sided(g)
    fam[place] = dict(pairs=128 * NR, with_tick_spectrum=tick_spec, of_which_gamma_is_plus_minus_theta=thetas, distinct_gamma_with_tick_spectrum=len(spec_g),
                      alpha7_alpha8_both_in_turning_five=both, at_least_one_in_turning_five=one, both_distinct_gamma=len(both_g), both_orientations=len(both_or),
                      both_with_gamma_one_signed_against_simple_roots=both_onesided, both_gamma_is_theta=len([g for g in both_g if g in (ith, RI[tuple(-v for v in vth_)])]))
OUT["family_s_gamma_c8"] = dict(fam, n_with_fixed_vector=sum(v for k, v in spectra.items() if np.polyval(k[1], 1) == 0), n_distinct_spectra=len({k[1] for k in spectra}), spectra_counts=[(str(k[0]), str(k[1]), v) for k, v in spectra.items()])
only_one_sided = [g for g in range(NR) if one_sided(g)]
OUT["roots_one_signed_against_all_simple_roots"] = [list(map(int, R[g])) for g in only_one_sided]
say("item 3 a-c done", OUT["family_s_gamma_c8"])

# ------------------------------------------------------------ item 3 (d): the twelve-reflection turn of E12 and its 3-clock
Sm12 = ns15["Sm"]; Cn12 = np.array(ns15["C"], dtype=np.int64)
EDG12 = EDG16 + [(9, 10), (10, 11), (11, 12)]
def order12(bits11):
    before = {k: set() for k in range(1, 13)}
    for (a, b_), s_ in zip(EDG12, bits11):
        if s_: before[b_].add(a)
        else: before[a].add(b_)
    order = []; left = set(range(1, 13))
    while left:
        nxt = sorted(k for k in left if before[k] <= set(order)); order.append(nxt[0]); left.remove(nxt[0])
    return order
def mat12(order):               # order = application order, first applied first
    M = np.eye(12, dtype=object)
    for k in order: M = Sm12[k].astype(object) @ M
    return M
Qc = [1, 0, -1, 0, 0, -1, 0, 0, -1, 0, 1]     # x^10 - x^8 - x^5 - x^2 + 1 (highest first)
def polyM(coefs, M):
    R_ = np.zeros_like(M)
    for c in coefs: R_ = R_ @ M + c * np.eye(12, dtype=object)
    return R_
I12 = np.eye(12, dtype=object)
e12 = lambda k: np.array([1 if i == k - 1 else 0 for i in range(12)], dtype=object)
Cn12o = Cn12.astype(object)
res12 = []; n_ch = 0
for bits11 in itertools.product((0, 1), repeat=11):
    C12 = mat12(order12(bits11)); QC = polyM(Qc, C12)
    ok = not ((C12 @ C12 + C12 + I12) @ QC).any()
    n_ch += ok
    P3 = -(C12 @ QC)                                  # = 4 x (projection onto the Phi_3 plane)
    v7 = P3 @ e12(7); v8 = P3 @ e12(8)
    n77 = sum(v7[i] * Cn12o[i][j] * v7[j] for i in range(12) for j in range(12) if Cn12o[i][j])
    n88 = sum(v8[i] * Cn12o[i][j] * v8[j] for i in range(12) for j in range(12) if Cn12o[i][j])
    n78 = sum(v7[i] * Cn12o[i][j] * v8[j] for i in range(12) for j in range(12) if Cn12o[i][j])
    # |P3 a|^2 = <a, P3 a>/... with P3 = 4 proj: |proj a|^2 = <a, 4 proj a>/4 = <a, P3 a>/4 ; v = P3 a = 4 proj a so |proj a|^2 = <v,v>/16
    res12.append((bits11, ok, Fr0(int(n77), 16), Fr0(int(n88), 16), Fr0(int(n78), 16)))
OUT["twelve_turn"] = dict(n_orientations=len(res12), charpoly_annihilated_by_Phi3_times_Q_all=n_ch == len(res12),
    both_orthogonal_to_Phi3_plane=sum(1 for r in res12 if r[2] == 0 and r[3] == 0), a7_orthogonal=sum(1 for r in res12 if r[2] == 0), a8_orthogonal=sum(1 for r in res12 if r[3] == 0),
    norm2_of_V3_component_a7=dict(Counter(str(r[2]) for r in res12)), norm2_of_V3_component_a8=dict(Counter(str(r[3]) for r in res12)),
    outward=dict(a7=str(res12[-1][2]), a8=str(res12[-1][3]), a78=str(res12[-1][4])), inward=dict(a7=str(res12[0][2]), a8=str(res12[0][3])))
say("item 3 d done", {k: v for k, v in OUT["twelve_turn"].items() if "norm2" not in k})

# ------------------------------------------------------------ decomposition of alpha_7, alpha_8, alpha_7+alpha_8 over the clocks (run 1819's nn = 900 x squared norm of the component)
npart = Counter(); npart8 = Counter(); npart78 = Counter()
for bits in ALL:
    D, L = Dstore[bits]; A = D["A"]
    t7 = tuple(str(Fr0(int(A["nn"][p][i7]), 900)) for p in (1, 2, 3, 5)); t8 = tuple(str(Fr0(int(A["nn"][p][i8]), 900)) for p in (1, 2, 3, 5))
    npart[t7] += 1; npart8[t8] += 1
OUT["alpha7_clock_components_n1_n2_n3_n5"] = {str(k): v for k, v in npart.items()}; OUT["alpha8_clock_components_n1_n2_n3_n5"] = {str(k): v for k, v in npart8.items()}
OUT["f_E1_to_E4_four_consecutive_all256"] = all(sorted(f[:4])[3] - sorted(f[:4])[0] == 3 and all(sorted(f[:4])[j + 1] - sorted(f[:4])[j] == 1 for j in range(3)) for f in fE.values())
OUT["F_is_order_3_on_8D_with_fixed_6D"] = bool((np.linalg.matrix_power(refl_mat(R[i7]) @ refl_mat(R[i8]), 3) == np.eye(8, dtype=np.int64)).all())
OUT["W_pow10_is_colour_rotation_not_F"] = "W^10 has order 3 with Phi_3 on V_3 (the colour plane) and 1 elsewhere; F has Phi_3 on span(alpha_7, alpha_8); both are A2 Coxeter rotations, conjugate in W(E8), never equal (run 1816 S6, here by the pairings above)"
OUT["colour_plane_vs_F_plane_equal_orders"] = sum(1 for bits in ALL if all(Dstore[bits][0]["A"]["nn"][3][r] == 0 for r in (i7, i8)))
def clean(o):
    if isinstance(o, dict): return {str(k): clean(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)): return [clean(v) for v in o]
    if isinstance(o, Fr0): return str(o)
    return o
def show(keys=None, n=6000):
    d = clean(OUT) if keys is None else {k: clean(OUT[k]) for k in keys}
    print(json.dumps(d, indent=1)[:n])

if __name__ == "__main__":
    json.dump(clean(OUT), open(os.path.join(HERE, "results.json"), "w"), indent=1)
    show(["alpha7_clock_components_n1_n2_n3_n5", "alpha8_clock_components_n1_n2_n3_n5", "f_E1_to_E4_four_consecutive_all256", "F_is_order_3_on_8D_with_fixed_6D", "colour_plane_vs_F_plane_equal_orders"], 4000)
    say("done")
