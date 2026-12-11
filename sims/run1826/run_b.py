"""Run 1826 stage B: the seats, the stack and the cuts in the new labels (exact). Head of sims/run1815/run.py exec'd (E12 form, seats)."""
import sys, itertools, json, io, contextlib, os
from collections import Counter, defaultdict
import numpy as np
src15 = open('<local-path>').read().split("# ---------- 1. the tick's orbit")[0]
with contextlib.redirect_stdout(io.StringIO()):
    exec(src15)
HERE = os.path.dirname(os.path.abspath(__file__))
FR = json.load(open(os.path.join(HERE, "frames.json")))
Fm = lambda s: Fr(s)
RES = {}
# ---- basic 12D objects (Fractions)
def ipF(x, y): return ip(x, y)
tau_ = tau; E_ = rowE
def nm(v): return tuple(str(x) for x in v)
# ---- B1: the row
RES["row_gram"] = [[str(ip(E_[a], E_[b])) for b in range(7)] for a in range(7)]
diffs = {}
for a in range(6):
    d = lin((1, E_[a]), (-1, E_[a + 1]))
    diffs[a + 1] = nm(d)
RES["row_successive_differences_E_a_minus_E_a+1"] = diffs
m = lin(*[(Fr(1, 7), x) for x in E_])
RES["m_pairings_with_nodes_1_to_12"] = [str(ip(m, e(k))) for k in range(1, 13)]
RES["m_norm"] = str(ip(m, m))
RES["E_pairings_with_nodes"] = {a + 1: [str(ip(E_[a], e(k))) for k in range(1, 13)] for a in range(7)}
sumE = lin(*[(1, x) for x in E_])
RES["sumE_equals"] = dict(norm=str(ip(sumE, sumE)), pair_u=str(ip(sumE, u)), pair_w=str(ip(sumE, w)), pair_rho=str(ip(sumE, rho)), pair_b=str(ip(sumE, b)))
# is m a combination of known things: tau1+tau2+tau3, tau4, n_j sum...
RES["E_i_minus_E_j_roots"] = all(ip(lin((1, E_[a]), (-1, E_[c])), lin((1, E_[a]), (-1, E_[c]))) == 2 for a in range(7) for c in range(a + 1, 7))
# which chain? differences of the row vs nodes 7..12:  E_a - E_{a+1} = +- alpha_{6+a} ?
chk = {}
for a in range(6):
    d = lin((1, E_[a]), (-1, E_[a + 1])); 
    chk[a + 1] = [k for k in range(1, 13) if d == e(k) or d == lin((-1, e(k)))]
RES["row_difference_is_node"] = {str(a): v for a, v in chk.items()}
# ---- the 8D side helpers
C8 = np.array([[int(C[i][j]) for j in range(8)] for i in range(8)], dtype=object)
def v8(v12): return [Fr(x) for x in v12[:8]]
def pair8(x, y): return sum(Fr(x[i]) * int(C8[i][j]) * Fr(y[j]) for i in range(8) for j in range(8) if C8[i][j] != 0)
def lab_vec(v12, fr):
    cs = fr["cs"]; csB = fr["csB"]; x = [Fr(s) for s in fr["x"]]
    y = [ip(v12, ext([Fr(c, 5) for c in cvec])) for cvec in cs]; yp = [ip(v12, ext([Fr(c, 5) for c in cvec])) for cvec in csB]
    f = sum(a * b_ for a, b_ in zip(y, x))
    return y, yp, f
def charges_of(y, f):
    Y = f / 6; T3 = (y[3] - y[4]) / 2; Q = T3 + Y
    return Y, T3, Q
# label dict of roots by coordinates
def rootkey(v8_): return tuple(int(x) for x in v8_)
def build_label_dict(fr): return {tuple(l["root"]): l for l in fr["labels"]}
def refl8(k_vec8, x8):   # x - <x,k> k, 8D integer simple-root coordinates, k a root (ints)
    c = pair8(x8, k_vec8); return [Fr(xx) - c * Fr(kk) for xx, kk in zip(x8, k_vec8)]
theta8 = [2, 3, 4, 6, 5, 4, 3, 2]
a7 = [0] * 6 + [1, 0]; a8 = [0] * 7 + [1]
def sk(vec8, x8): return refl8(vec8, x8)

for fname in ("project", "tower_storey"):
    fr = FR[fname]; LD = build_label_dict(fr); out = {}
    roots = list(LD.keys())
    # (1) seats' labels: tau_j and E_a
    seats = {}
    for a in range(7):
        y, yp, f = lab_vec(E_[a], fr); Y, T3, Q = charges_of(y, f)
        seats["E%d" % (a + 1)] = dict(y=[str(v) for v in y], yp=[str(v) for v in yp], f=str(f), Y=str(Y), T3=str(T3), Q=str(Q))
    out["seats"] = seats
    # components: A-part norm (still) and B-part norm (turning)
    def partnorms(v12):
        y, yp, f = lab_vec(v12, fr)
        return sum(t * t for t in y) - sum(y) ** 2 / 5, sum(t * t for t in yp) - sum(yp) ** 2 / 5
    out["seat_part_norms_still_turning"] = {"E%d" % (a + 1): [str(t) for t in partnorms(E_[a])] for a in range(7)}
    out["tau_total_norm"] = {j: str(ip(tau_[j - 1], tau_[j - 1])) for j in (1, 2, 3, 4)}
    # differences E_a - E_b: roots; their labels (alpha7, alpha8, ...)
    def root_label_of(v12):
        key = rootkey([int(x) for x in v12[:8]]) if all(Fr(x).denominator == 1 for x in v12[:8]) and all(x == 0 for x in v12[8:]) else None
        return LD.get(key)
    d78 = {}
    for nm_, v in (("alpha7", e(7)), ("alpha8", e(8))):
        l = root_label_of(v)
        d78[nm_] = None if l is None else dict(kind=l["kind"], y=l["y"], yp=l["yp"], f=l["f"], Y=l["Y"], T3=l["T3"], Q=l["Q"], col=l["col"], wk=l["wk"], tl=l["tl"])
    out["alpha7_alpha8_labels"] = d78
    # nodes 1..9 labels (E8 nodes 1..8 and theta)
    out["nodes_1_8_labels"] = {k: dict(kind=LD[tuple(int(i == k - 1) for i in range(8))]["kind"], Q=LD[tuple(int(i == k - 1) for i in range(8))]["Q"], f=LD[tuple(int(i == k - 1) for i in range(8))]["f"], tl=LD[tuple(int(i == k - 1) for i in range(8))]["tl"], col=LD[tuple(int(i == k - 1) for i in range(8))]["col"], wk=LD[tuple(int(i == k - 1) for i in range(8))]["wk"]) for k in range(1, 9)}
    lt = LD[tuple(theta8)]
    out["theta"] = dict(kind=lt["kind"], y=lt["y"], yp=lt["yp"], f=lt["f"], Y=lt["Y"], T3=lt["T3"], Q=lt["Q"], col=lt["col"], wk=lt["wk"], tl=lt["tl"])
    # beta_k = -(tau_{4-k} - tau_4) = tau_4 - tau_{4-k}, k=1,2,3; X = tau_3 - tau_4 (E8 part) ; also tau_j - tau_k roots
    bet = {}
    for k in (1, 2, 3):
        v = lin((1, tau_[3]), (-1, tau_[3 - k])); key = rootkey([int(x) for x in v[:8]])
        l = LD.get(key)
        bet[str(k)] = None if l is None else dict(root=list(key), kind=l["kind"], f=l["f"], Y=l["Y"], Q=l["Q"], T3=l["T3"], col=l["col"], wk=l["wk"], tl=l["tl"])
    out["beta_k"] = bet
    vX = lin((1, tau_[2]), (-1, tau_[3])); lX = LD.get(rootkey([int(x) for x in vX[:8]]))
    out["X_label_part_tau3_minus_tau4"] = None if lX is None else dict(root=lX["root"], kind=lX["kind"], f=lX["f"], Y=lX["Y"], Q=lX["Q"], T3=lX["T3"], col=lX["col"], wk=lX["wk"], tl=lX["tl"])
    # (2) label preservation of s7, s8, s_theta (E8 part of s9) on all 240 roots
    def lbl(l): return (tuple(l["w"]), l["T3"], l["Y"])
    def lbl_dims(l): return (l["col"], l["wk"], l["Y"])
    def apply(vec8, rt): return rootkey(refl8(vec8, list(rt)))
    pres = {}
    for nmx, vec in (("s7", a7), ("s8", a8), ("s9(E8 part = s_theta)", theta8)):
        full = sum(lbl(LD[r]) == lbl(LD[apply(vec, r)]) for r in roots)
        dims = sum(lbl_dims(LD[r]) == lbl_dims(LD[apply(vec, r)]) for r in roots)
        kindp = sum(LD[r]["kind"] == LD[apply(vec, r)]["kind"] for r in roots)
        tlp = sum(LD[r]["tl"] == LD[apply(vec, r)]["tl"] for r in roots)
        pres[nmx] = dict(full_label_w_T3_Y=full, col_wk_Y=dims, same_kind=kindp, same_turning_label=tlp, ordinary_pairing_of_root_with_still_A4_zero=None)
    # old nodes for comparison: s1..s6
    for k in range(1, 7):
        vec = [int(i == k - 1) for i in range(8)]
        pres["s%d" % k] = dict(full_label_w_T3_Y=sum(lbl(LD[r]) == lbl(LD[apply(vec, r)]) for r in roots), same_kind=sum(LD[r]["kind"] == LD[apply(vec, r)]["kind"] for r in roots))
    out["label_preservation_count_of_240"] = pres
    # F = s7 s8 (applied: s8 first then s7?): tau_1->tau_2->tau_3->tau_1; compute as x -> s7(s8(x))
    def Fx(rt): return rootkey(refl8(a7, refl8(a8, list(rt))))
    out["F_labels"] = dict(full=sum(lbl(LD[r]) == lbl(LD[Fx(r)]) for r in roots), kind=sum(LD[r]["kind"] == LD[Fx(r)]["kind"] for r in roots), tl=sum(LD[r]["tl"] == LD[Fx(r)]["tl"] for r in roots),
                           kind_pairs=dict(Counter((LD[r]["kind"], LD[Fx(r)]["kind"]) for r in roots).most_common(40)) if False else None)
    out["F_kind_changes"] = {str(k): v for k, v in sorted(Counter((LD[r]["kind"], LD[Fx(r)]["kind"]) for r in roots if LD[r]["kind"] != LD[Fx(r)]["kind"]).items())[:60]}
    matterk = {"Q", "u^c", "d^c", "L", "e^c"}
    out["F_matter_to_matter"] = sum(1 for r in roots if LD[r]["kind"] in matterk and LD[Fx(r)]["kind"] in matterk); out["n_matter_particles_roots"] = sum(1 for r in roots if LD[r]["kind"] in matterk)
    # F on the turning objects and still objects: parts
    def ob8(c): return [Fr(v, 5) for v in c]
    def Fv(x8): return refl8(a7, refl8(a8, x8))
    def parts(x8):
        v12 = ext(x8); y, yp, f = lab_vec(v12, fr); return y, yp
    Fturn = []
    for a in range(5):
        x8 = ob8(fr["csB"][a]); fx = Fv(x8); y, yp = parts(fx)
        y0, yp0 = parts(x8)
        Fturn.append(dict(obj=a, still_part_of_image=[str(v) for v in y], turning_part_of_image=[str(v) for v in yp]))
    out["F_on_turning_objects"] = Fturn
    Fst = []
    for i in range(5):
        x8 = ob8(fr["cs"][i]); fx = Fv(x8); y, yp = parts(fx)
        Fst.append(dict(obj=i, still_part_of_image=[str(v) for v in y], turning_part_of_image=[str(v) for v in yp]))
    out["F_on_still_objects"] = Fst
    out["F_moves_A4s"] = dict(turning_into_still=any(any(Fm_ != 0 for Fm_ in map(Fr, t["still_part_of_image"])) for t in Fturn), still_into_turning=any(any(Fr(v) != 0 for v in t["turning_part_of_image"]) for t in Fst))
    # F 3-cycle of seats: tau1->tau2->tau3->tau1
    # (3) s7,s8 and the fives: which of the 20 turning roots and 20 still roots does s7/s8 map inside
    Bset = {tuple(l["root"]) for l in fr["labels"] if l["kind"] == "nu^c/singlet"}
    Sset = {tuple(l["root"]) for l in fr["labels"] if l["kind"] in ("gluon", "W", "X")}
    for nmx, vec in (("s7", a7), ("s8", a8)):
        out[nmx + "_turning_roots_to_turning"] = sum(apply(vec, r) in Bset for r in Bset)
        out[nmx + "_still_roots_to_still"] = sum(apply(vec, r) in Sset for r in Sset)
        out[nmx + "_in_turning_A4"] = tuple(vec) in Bset; out[nmx + "_in_still_A4"] = tuple(vec) in Sset
    out["theta_in_turning_A4"] = tuple(theta8) in Bset; out["theta_in_still_A4"] = tuple(theta8) in Sset
    # roots orthogonal to alpha7, alpha8, theta (Weyl-invariance)
    # (4) day readings on seats: f on E_a (new b) vs run1815 b
    out["f_on_E"] = [str(lab_vec(E_[a], fr)[2]) for a in range(7)]
    out["ip_b_E_run1815_sign"] = [str(ip(b, E_[a])) for a in range(7)]
    out["Y_prime_on_E_f_over_6"] = [str(lab_vec(E_[a], fr)[2] / 6) for a in range(7)]
    out["f_on_n_links"] = [str(sum(Fr(s) * ip(n[j], ext([Fr(c, 5) for c in cvec])) for s, cvec in zip(fr["x"], fr["cs"]))) for j in range(4)]
    # does b vanish on the turning five: f(c'_a) = sum x_i <c'_a, c_i> = 0 by orthogonality
    out["f_of_turning_objects"] = [str(sum(Fr(s) * ip(ext([Fr(c, 5) for c in cb]), ext([Fr(c, 5) for c in cvec])) for s, cvec in zip(fr["x"], fr["cs"]))) for cb in fr["csB"]]
    # ---- full seat vectors: pairings of tau_j with still objects and turning objects
    RES[fname] = out
json.dump(RES, open(os.path.join(HERE, "results_B.json"), "w"), indent=1, default=str)
print("done B")

# ---- extra: old labels' preservation by s_k and the family cycle, and F: same label, different turning label
def old_lbl(rt):
    pr = [pair8(list(rt), [int(i == k) for i in range(8)]) for k in range(8)]       # pairings with nodes
    col = (pr[0], pr[2]); T3 = pr[1] / 2; Yold = Fr(rt[4]) - Fr(5, 6) * rt[3]
    return (col, T3, Yold)
RES["old_label_preservation_of_240"] = {}
LD0 = build_label_dict(FR["project"]); roots0 = list(LD0.keys())
for nmx, vec in (("s7", a7), ("s8", a8), ("s9(E8 part = s_theta)", theta8), ("s1", [1,0,0,0,0,0,0,0]), ("s2", [0,1,0,0,0,0,0,0]), ("s3", [0,0,1,0,0,0,0,0]), ("s4", [0,0,0,1,0,0,0,0]), ("s5", [0,0,0,0,1,0,0,0]), ("s6", [0,0,0,0,0,1,0,0])):
    RES["old_label_preservation_of_240"][nmx] = sum(old_lbl(r) == old_lbl(rootkey(refl8(vec, list(r)))) for r in roots0)
RES["old_labels_of_alpha7_alpha8_theta"] = {"a7": str(old_lbl(tuple(a7))), "a8": str(old_lbl(tuple(a8))), "theta": str(old_lbl(tuple(theta8)))}
for fname in ("project", "tower_storey"):
    fr = FR[fname]; LD = build_label_dict(fr); roots = list(LD.keys())
    def lbl(l): return (tuple(l["w"]), l["T3"], l["Y"])
    def Fx(rt): return rootkey(refl8(a7, refl8(a8, list(rt))))
    def F2(rt): return Fx(Fx(rt))
    o = {}
    for nmx, fn in (("F", Fx), ("F2", F2), ("s7", lambda r: rootkey(refl8(a7, list(r)))), ("s8", lambda r: rootkey(refl8(a8, list(r))))):
        same = [r for r in roots if lbl(LD[r]) == lbl(LD[fn(r)]) and fn(r) != r]
        o[nmx] = dict(moved=sum(1 for r in roots if fn(r) != r), moved_same_full_label=len(same), moved_same_label_different_tl=sum(1 for r in same if LD[r]["tl"] != LD[fn(r)]["tl"]),
                      moved_same_label_same_tl=sum(1 for r in same if LD[r]["tl"] == LD[fn(r)]["tl"]))
    RES[fname]["F_same_label_diff_turning"] = o
    # f on tau_1..4 and Y' on them and T3, Q
json.dump(RES, open(os.path.join(HERE, "results_B.json"), "w"), indent=1, default=str)
print(json.dumps(RES["old_label_preservation_of_240"]), RES["old_labels_of_alpha7_alpha8_theta"])
print(RES["project"]["F_same_label_diff_turning"])

# ---- extra: the copies' vectors in the tick's frame: tau'_a = -c_w/2 + c'_a (w a weak object), a = ring object
EXTRA = {}
for fname in ("project", "tower_storey"):
    fr = FR[fname]; LD = build_label_dict(fr)
    cs = [[Fr(c, 5) for c in v] for v in fr["cs"]]; csB = [[Fr(c, 5) for c in v] for v in fr["csB"]]
    o = {}
    for wi in (3, 4):
        taup = [[-cs[wi][i] / 2 + csB[a][i] for i in range(8)] for a in range(5)]
        gram = [[str(pair8(taup[a], taup[c])) for c in range(5)] for a in range(5)]
        sums = {}
        for a in range(5):
            for c in range(a + 1, 5):
                v = [taup[a][i] + taup[c][i] for i in range(8)]
                key = tuple(int(x) for x in v) if all(Fr(x).denominator == 1 for x in v) else None
                l = LD.get(key) if key else None
                sums[(a, c)] = None if l is None else (l["kind"], l["Q"], l["T3"], l["col"], l["f"])
        o["weak_object_%d" % (wi + 1)] = dict(gram_is_identity=all(gram[a][c] == ("1" if a == c else "0") for a in range(5) for c in range(5)),
                                              pair_sums={str(k): v for k, v in sums.items()},
                                              n_pair_sums_roots=sum(v is not None for v in sums.values()))
        # f and labels of tau'_a themselves
        o["weak_object_%d" % (wi + 1)]["f_tau_prime"] = [str(sum(Fr(s) * pair8(taup[a], cs[i]) for i, s in enumerate(fr["x"]))) for a in range(5)]
    EXTRA[fname] = o
json.dump(EXTRA, open(os.path.join(HERE, "results_B2.json"), "w"), indent=1)
for fname in EXTRA:
    for k, v in EXTRA[fname].items(): print(fname, k, v["gram_is_identity"], v["n_pair_sums_roots"], v["f_tau_prime"], list(v["pair_sums"].values())[:3])
