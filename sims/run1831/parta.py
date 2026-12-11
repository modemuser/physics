"""Item 1: the element g (g W g^-1 = H0, g b = omega_4): its 30 choices, shortest, involutions, reflection factorisation,
action on old labels, seats, Higgs-shaped roots; relation to run 1825's g and s_gamma0. Exact integers/Fractions."""
import sys, os
sys.path.insert(0, "<local-path>")
from lib1829 import *
import part4
from part4 import g8, W, bI, H0, word_g
import part1
RA = {}
Minv = lambda M: np.rint(np.linalg.inv(M)).astype(np.int64)
POS = [i for i in range(NR) if (R[i] >= 0).all()]
def length(M):
    return sum(1 for i in POS if (M @ R[i] < 0).any())
def rank_(M): return int(np.linalg.matrix_rank((M - I8).astype(float)))
def info(M):
    return dict(length=length(M), refl_len=rank_(M), order=order_of_mat(M), invol=bool((M @ M == I8).all()), trace=int(np.trace(M)),
                n_neg_roots=sum(1 for i in range(NR) if ((M @ R[i]) == -R[i]).all()))
assert (g8 @ W @ Minv(g8) == H0).all() and (g8 @ bI == omega4).all()
# the 30 choices H0^k g8 (and the 30 with -1: they send b to -omega_4)
P = I8.copy(); choices = []
for k in range(30):
    choices.append((k, P @ g8)); P = H0 @ P
tab = []
for k, M in choices:
    d = info(M); d["k"] = k
    d["neg_g_length"] = length(-M)
    tab.append(d)
RA["thirty_choices"] = tab
RA["lengths"] = sorted(d["length"] for d in tab)
RA["involutions_among_30"] = [d["k"] for d in tab if d["invol"]]
RA["word_g_length_from_1829"] = len(word_g)
best = min(tab, key=lambda d: (d["length"], d["k"]))
RA["shortest_k"] = best["k"]; RA["shortest_info"] = best
# also reflection length minimum and which k
RA["min_refl_len"] = min(d["refl_len"] for d in tab); RA["refl_len_hist"] = dict(Counter(d["refl_len"] for d in tab))
RA["orders_hist"] = dict(Counter(d["order"] for d in tab))
# does any choice commute with something natural: H0, F, W
F = Sk8[7] @ Sk8[8]
RA["commutes_with_F"] = [d["k"] for (k, M), d in zip(choices, tab) if (M @ F == F @ M).all()]
RA["commutes_with_H0"] = [d["k"] for (k, M), d in zip(choices, tab) if (M @ H0 == H0 @ M).all()]
RA["g_inv_equals_g_conj"] = [d["k"] for (k, M), d in zip(choices, tab) if (Minv(M) @ H0 @ M == W).all()]   # all
# g^-1 vs g: g Hinv g^-1 etc.; relation g^2 in centraliser of W?
# --- run 1825 g: shortest element carrying b to omega_4
def gen_cos(sign=-1):
    v = sign * bI; M = I8.copy()
    while True:
        pr = C8 @ v; neg = [k for k in range(8) if pr[k] < 0]
        if not neg: return M
        k = neg[0]; v = Sk8[k + 1] @ v; M = Sk8[k + 1] @ M
g0 = gen_cos(); assert (g0 @ (-bI) == omega4).all()      # run 1825's convention: the day vector there is -bI (pairings (2,3,2,-6,1,1,1,1))
g0p = gen_cos(+1)
def minimise(M):
    # left coset W_L M: reduce while some s_i (i != 4) lowers the length
    while True:
        ch = False
        for i in (1, 2, 3, 5, 6, 7, 8):
            Q = Sk8[i] @ M
            if length(Q) < length(M): M = Q; ch = True; break
        if not ch: return M
g25 = minimise(g0)
RA["g1825"] = info(g25)
g25p = minimise(g0p)        # the same with b = +bI (what run 1829 used)
RA["g_with_plus_b_shortest"] = info(g25p); RA["g_with_plus_b_equals_g8"] = bool((g25p == g8).all())
RA["neg_g1825_carries_b_to_omega4"] = bool(((-g25) @ bI == omega4).all())
Wp = g25 @ W @ Minv(g25)
RA["g1825_takes_W_to_a_Coxeter_elt_of_W_L_with_the_same_clocks"] = bool(all(kernel_roots(Wp, p) == kernel_roots(H0, p) for p in (2, 3, 5)))
RA["W_prime_equals_H0"] = bool((Wp == H0).all())
RA["W_prime_in_the_16"] = bool(any((Wp == M).all() for M in part1.H16))
RA["neg_g1825_conjugates_W_to_H0"] = bool(((-g25) @ W @ Minv(-g25) == H0).all())
h_ = g8 @ Minv(-g25)   # in W_L?
RA["g1829_g1825inv_fixes_omega4"] = bool((h_ @ omega4 == omega4).all())
RA["g1829_g1825inv_order"] = order_of_mat(h_); RA["g1829_g1825inv_length"] = length(h_)
# which of the 30 choices is closest (shortest h) to g1825: length of g_k g25^-1
RA["dist_to_neg_g1825"] = {d["k"]: length(M @ Minv(-g25)) for (k, M), d in zip(choices, tab)}
RA["neg_g1825_is_in_the_30"] = [d["k"] for (k, M), d in zip(choices, tab) if (M == -g25).all()]
# the 4 orthogonal roots of g1825
neg25 = [i for i in range(NR) if ((g25 @ R[i]) == -R[i]).all()]
pos25 = [i for i in neg25 if (R[i] >= 0).all()]
def cls(v): return lh.classify_root(tuple(int(t) for t in v))
def lab(v):
    v = np.asarray(v); return dict(cls=cls(v), h=int(v[3]), col=(ip8(v, I8[0]), ip8(v, I8[2])), weak=ip8(v, I8[1]),
                                   Y=str(Fr(int(v[4])) - Fr(5, 6) * int(v[3])), root=[int(t) for t in v])
RA["g1825_neg_roots_pos"] = [lab(R[i]) for i in pos25]
orth = all(ip8(R[a], R[b]) == 0 for a in pos25 for b in pos25 if a != b)
RA["g1825_neg_pos_count"] = len(pos25); RA["g1825_4_pairwise_orthogonal"] = orth
prod = I8.copy()
for i in pos25: prod = refl_r(R[i]) @ prod
RA["g1825_equals_product_of_the_4_reflections"] = bool((prod == g25).all())
# relation to s_gamma0
Sg0 = refl_r(gamma0)
RA["s_gamma0_omega4_is_6Yv"] = [int(t) for t in Sg0 @ omega4]
RA["gamma0_class"] = lab(gamma0)
RA["gamma0_among_g1825_4"] = RI[tuple(gamma0)] in pos25 or RI[tuple(-gamma0)] in neg25 and False
# g canonical: the shortest of 30; its reflection factorisation, greedy
kbest = best["k"]
gc = dict(choices)[kbest]
def refl_factor(M):
    fac = []
    cur = M.copy()
    while rank_(cur) > 0:
        found = None
        for i in range(NR):
            Q = refl_r(R[i]) @ cur
            if rank_(Q) == rank_(cur) - 1: found = i; break
        assert found is not None
        fac.append(found); cur = refl_r(R[found]) @ cur
    return fac     # M = s_f1 s_f2 ... s_fk  (leftmost applied last): since cur_{j+1} = s_fj cur_j, M = s_f1 ... s_fk cur_end, cur_end = I
fac = refl_factor(gc)
chk = I8.copy()
for i in reversed(fac): chk = refl_r(R[i]) @ chk
# careful: M = s_f1 s_f2 ... s_fk ; apply s_fk first
chk = I8.copy()
for i in fac: chk = chk @ refl_r(R[i])
RA["canon_factor_check"] = bool((chk == gc).all())
RA["canon_factor_len"] = len(fac)
RA["canon_factor_roots_old"] = [lab(R[i]) for i in fac]
RA["canon_factor_pairwise_pairings"] = [[ip8(R[a], R[b]) for b in fac] for a in fac]
# fixed space of g_canon: dimension, spanned by ...
RA["canon_fixed_dim"] = 8 - rank_(gc)
RA["canon_fixed_space_contains_omega4"] = bool((gc @ omega4 == omega4).all())
# reflection-length minimum over ALL elements with g W g^-1 = H0 (any b-sign): also with -1: -g maps b to -omega4; refl-length
RA["neg_canon_info"] = info(-gc)
# action on old directions (root coordinates; Fractions)
def FV(t): return tuple(Fr(int(v)) if not isinstance(v, Fr) else v for v in t)
def matF(M, v): return tuple(sum(Fr(int(M[i][j])) * v[j] for j in range(8)) for i in range(8))
al = lambda k: tuple(Fr(int(i == k - 1)) for i in range(8))
basis = {"a1": al(1), "T3": tuple(Fr(t) / 2 for t in al(2)), "a3": al(3), "Y": tuple(Fr(t) for t in lh.Yv), "B-L": tuple(Fr(t) for t in lh.BLv),
         "a7": al(7), "a8": al(8), "theta": FV(THETA)}
names = list(basis)
Bm = sp.Matrix([[sp.Rational(basis[n][i].numerator, basis[n][i].denominator) for n in names] for i in range(8)])
def expand(v):
    s = Bm.LUsolve(sp.Matrix([sp.Rational(t.numerator, t.denominator) for t in v]))
    return {n: str(s[i]) for i, n in enumerate(names) if s[i] != 0}
Qv = tuple(Fr(t) for t in lh.Qv)
objs = {"colour_a1": al(1), "colour_a3": al(3), "weak_a2": al(2), "Y": basis["Y"], "Q": Qv, "B-L": basis["B-L"], "theta": FV(THETA), "omega4": FV(omega4)}
gm = Minv(gc)
act = {}
for nm, v in objs.items():
    act[nm] = dict(g=expand(matF(gc, v)), g_inv=expand(matF(gm, v)), norm=str(fip(v, v)), norm_g=str(fip(matF(gc, v), matF(gc, v))))
RA["g_action_old_directions"] = act
# g on roots: classes of g(old colour roots), g(weak roots), g^-1 of them, and of the long arm roots
def roots_of(idx): return [R[i] for i in idx]
col_idx = kernel_roots(H0, 3); weak_idx = kernel_roots(H0, 2); long_idx = kernel_roots(H0, 5)
def kinds(vs): return dict(Counter(cls(v).split("[")[0] if cls(v).startswith("matter") else cls(v) for v in vs))
RA["g_inv_of_old_colour_roots_kinds"] = kinds([gm @ R[i] for i in col_idx])
RA["g_inv_of_old_weak_roots_kinds"] = kinds([gm @ R[i] for i in weak_idx])
RA["g_inv_of_old_long_arm_kinds"] = kinds([gm @ R[i] for i in long_idx])
RA["g_of_old_colour_roots_kinds"] = kinds([gc @ R[i] for i in col_idx])
RA["g_of_old_weak_roots_kinds"] = kinds([gc @ R[i] for i in weak_idx])
RA["g_of_old_long_arm_kinds"] = kinds([gc @ R[i] for i in long_idx])
RA["g_inv_old_weak_roots_detail"] = [lab(gm @ R[i]) for i in weak_idx]
# the highest root; the 12 neutral Higgs-shaped roots
RA["g_theta"] = lab(gc @ THETA); RA["g_theta_is_matter_u3"] = cls(gc @ THETA)
RA["g_inv_theta"] = lab(gm @ THETA)
RA["g_of_12_neutral_Higgs_kinds"] = kinds([gc @ np.array(r) for r in lh.HIGGS_NEUTRAL_ROOTS])
RA["g_inv_of_12_neutral_Higgs_kinds"] = kinds([gm @ np.array(r) for r in lh.HIGGS_NEUTRAL_ROOTS])
RA["g_fixes_how_many_Higgs12"] = sum(1 for r in lh.HIGGS_NEUTRAL_ROOTS if tuple(int(t) for t in gc @ np.array(r)) in set(map(tuple, lh.HIGGS_NEUTRAL_ROOTS)))
# seats: tau_j (8-d part); copies' vectors tau_1..tau_4 (NS["tau8"])
tau8 = NS["tau8"]
seat = {}
for j in (1, 2, 3, 4):
    t = FV(tau8[j])
    seat[f"tau{j}"] = dict(norm=str(fip(t, t)), g=expand(matF(gc, t)), g_inv=expand(matF(gm, t)), tau=expand(t),
                           g_pair_omega4=str(fip(matF(gc, t), FV(omega4))), pair_b=str(fip(t, FV(bI))))
RA["g_on_seats"] = seat
taus = {j: FV(tau8[j]) for j in (1, 2, 3, 4)}
gt = {j: matF(gc, taus[j]) for j in taus}
RA["g_tau_j_equals_tau_k_or_other"] = {j: [k for k in taus if gt[j] == taus[k]] for j in taus}
RA["g_tau_differences"] = {f"{j}-{k}": expand(tuple(a - b for a, b in zip(gt[j], gt[k]))) for j in (1, 2, 3) for k in (j + 1, 4) if k > j}
# highest root theta; reading of g(tau) by omega4: h-readings of the seats after g (= b-readings before)
RA["omega4_readings_on_g_tau_j"] = {j: str(fip(gt[j], FV(omega4))) for j in taus}
RA["b_readings_on_tau_j"] = {j: str(fip(taus[j], FV(bI))) for j in taus}
# extra: s_gamma0 g, the involution h = g8 (-g1825)^-1 in W_L, pairings of gamma0 with the four roots
RA["s_gamma0_g_length_and_carries_b_to"] = dict(length=length(Sg0 @ g8), image_of_b=[int(t) for t in Sg0 @ g8 @ bI], is_6Yv=[int(t) for t in Sg0 @ g8 @ bI] == [int(6 * t) for t in lh.Yv] if False else None)
RA["s_gamma0_g_b_equals_s_gamma0_omega4"] = bool((Sg0 @ g8 @ bI == Sg0 @ omega4).all())
RA["pairings_gamma0_with_the_4_orthogonal_roots_of_g1825"] = [ip8(gamma0, R[i]) for i in pos25]
hh = h_
RA["h_involution_info"] = info(hh); RA["h_minus1_roots"] = [lab(R[i]) for i in range(NR) if ((hh @ R[i]) == -R[i]).all() and (R[i] >= 0).all()]
RA["h_pairings_with_gamma0"] = [ip8(gamma0, R[i]) for i in range(NR) if ((hh @ R[i]) == -R[i]).all() and (R[i] >= 0).all()]
RA["g8_is_unique_shortest_carrier_of_b_to_omega4_length_equals_#{a>0:<b,a><0}"] = (length(g8), sum(1 for i in POS if ip8(R[i], bI) < 0))
RA["g1825_length_equals_#{a>0:<-b,a><0}"] = (length(g25), sum(1 for i in POS if ip8(R[i], -bI) < 0))
RA["minus_g1825_length"] = length(-g25)
if __name__ == "__main__":
    for k, v in RA.items():
        if k not in ("thirty_choices",): print(k, "=", v)
    for d in tab: print(d)
