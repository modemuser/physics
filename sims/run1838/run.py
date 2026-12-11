"""Run 1838: the day's minus sign: lifts t w^, the affine Tits lift, who flips, the Z2 grading, E7 x A1, the hub-less turn, g(gamma)."""
import json, os, sys, time, itertools, random
from fractions import Fraction as Fr
from math import gcd
from collections import Counter
import numpy as np, sympy as sp
HERE = os.path.dirname(os.path.abspath(__file__))
T00 = time.time()
src = open("<local-path>").read().split("# ---- second Cartan")[0]
exec(src)
OUT = {}
def say(*a): print(f"[{time.time()-T00:6.1f}s]", *a, flush=True)
Wf = Whf
def ipv(u, v): return int(np.asarray(u) @ CM @ np.asarray(v))
# ---------- gamma, b, the sign element
gl = [i for i in range(240) if (Wp[15] @ R[i] == -R[i]).all()]
OUT["roots_reversed_by_W15"] = [roots[i] for i in gl]
gvec = R[gl[0]].copy(); gam_i = gl[0]; neg_i = gl[1]
assert (gvec == -R[neg_i]).all() and ipv(gvec, gvec) == 2
bint = np.array([int(v) for v in sp.Matrix(CM.tolist()).inv() * sp.Matrix(g.tolist())], dtype=np.int64)    # b in simple-root coordinates (E8 unimodular: integral)
assert (CM @ bint == g).all() and ipv(bint, bint) == 30 and ipv(bint, gvec) == 0
gp = R @ CM @ gvec                      # <alpha, gamma>
OUT["gamma_in_simple_root_coords"] = gvec.tolist(); OUT["b_in_simple_root_coords"] = bint.tolist()
OUT["f_mod2_equals_gamma_pairing_mod2"] = bool(((fvals - gp) % 2 == 0).all())
P30 = P[30]
OUT["w30_is_diagonal"] = bool((P30 == np.diag(np.diag(P30))).all())
OUT["w30_equals_(-1)^<alpha,gamma>_on_roots_and_1_on_h"] = bool((np.diag(P30)[:240] == (-1) ** (gp % 2)).all() and (np.diag(P30)[240:] == 1).all())
# ---------- item 1b: the lattice
v = bint + gvec
OUT["(b+gamma)/2_integral"] = bool((v % 2 == 0).all()); OUT["(b-gamma)/2_integral"] = bool(((bint - gvec) % 2 == 0).all())
OUT["b/2_integral"] = bool((bint % 2 == 0).all()); OUT["gamma/2_integral"] = bool((gvec % 2 == 0).all())
OUT["norm_(b+gamma)/2"] = ipv(v // 2, v // 2) if (v % 2 == 0).all() else None
OUT["b_and_gamma_mod_2_coordinates"] = [(bint % 2).tolist(), (gvec % 2).tolist()]
# is gamma/2 + c b in the root lattice only for c in 1/2+Z ? lattice L2 = E8 meet plane = Zb+Zgamma+Z(b+gamma)/2 (index 2): by hand; check duality: <alpha, gamma/2 + c b> integral for all roots?
def integral_for_all(c):   # exact
    return all(((Fr(int(gp[i]), 2) + c * int(fvals[i])).denominator == 1) for i in range(240))
tab = {}
for q in range(1, 13):
    for p in range(0, q):
        if gcd(p, q) != 1 and not (p == 0 and q == 1): continue
        c = Fr(p, q)
        # order m of the diagonal element D_c: phases exp(2 pi i (gp/2 + c f))
        den = 1
        for i in range(240):
            fr = Fr(int(gp[i]), 2) + c * int(fvals[i]); den = den * fr.denominator // gcd(den, fr.denominator)
        tab[str(c)] = {"m": den, "order_of_t_w_hat": 30 * den}
OUT["order_of_lift_t_w_vs_c_mod_1"] = tab
OUT["order30_exactly_for_c_mod_1"] = [k for k, v_ in tab.items() if v_["m"] == 1]
OUT["order60_for_c_mod_1"] = [k for k, v_ in tab.items() if v_["m"] == 2]
# ---------- item 1a: numerical check of (t w^)^30 = exp(2 pi i ad(gamma/2 + c b))
rngx = np.random.default_rng(38)
res = []
for _ in range(6):
    x = rngx.normal(size=8) * 0.7
    Td = np.concatenate([np.exp(2j * np.pi * (R @ CM @ x)), np.ones(8)]); M = np.diag(Td) @ Wf
    M30 = np.linalg.matrix_power(M, 30)
    c = 30 * ipv(x, bint) / 30.0 if False else float(x @ CM @ bint)
    pred = np.concatenate([np.exp(2j * np.pi * (gp / 2 + c * fvals)), np.ones(8)])
    res.append(float(np.abs(M30 - np.diag(pred)).max()))
OUT["residual_(tw)^30_vs_exp(2 pi i ad(gamma/2+cb))_6_random_x"] = res
# explicit order-30 lift: x = b/60 (c = <x,b> = 1/2)
x30 = bint / 60.0; Tt = np.concatenate([np.exp(2j * np.pi * (R @ CM @ x30)), np.ones(8)]); M = np.diag(Tt) @ Wf
Mk = {k: np.linalg.matrix_power(M, k) for k in (1, 2, 3, 5, 6, 10, 15, 30)}
OUT["lift_c_half_residual_M30_minus_I"] = float(np.abs(Mk[30] - np.eye(248)).max())
OUT["lift_c_half_distance_of_M6_M10_M15_from_I"] = {k: float(np.abs(Mk[k] - np.eye(248)).max()) for k in (6, 10, 15)}
OUT["lift_c_half_order"] = 30 if (np.abs(Mk[30] - np.eye(248)).max() < 1e-9 and all(np.abs(Mk[k] - np.eye(248)).max() > 0.5 for k in (6, 10, 15))) else "check"
evs = np.linalg.eigvals(M); kk = np.rint(np.angle(evs) / (2 * np.pi) * 30).astype(int) % 30
OUT["lift_c_half_eigenvalue_30ths_multiplicities"] = dict(sorted(Counter(kk.tolist()).items()))
OUT["lift_c_half_phase_dev"] = float(np.abs(((np.angle(evs) / (2 * np.pi) * 30 + 0.5) % 1) - 0.5).max())
# the lift with c = 1/2 is an automorphism: t is a torus element, Ad(t) is (diagonal, exp ad), so yes; check on 20 random pairs
say("item 1a/b done")
# ---------- item 4: E7 + A1, grading
Eg, Fg = ad[gam_i], ad[neg_i]
Hg = Eg @ Fg - Fg @ Eg
Hexp = np.diag(np.concatenate([gp.astype(float), np.zeros(8)]))
OUT["[e,f]_acts_as_<alpha,gamma>_on_roots_residual"] = float(np.abs(Hg - Hexp)[:240, :240].max())
sgn_ef = 1.0
if np.abs(Hg - Hexp).max() > 1e-9:
    sgn_ef = -1.0; Fg = -Fg; Hg = Eg @ Fg - Fg @ Eg
OUT["sl2_triple_sign_flip_of_f"] = sgn_ef < 0
OUT["sl2_triple_ok_ad_h_ef"] = [float(np.abs(Hg @ Eg - Eg @ Hg - 2 * Eg).max()), float(np.abs(Hg @ Fg - Fg @ Hg + 2 * Fg).max())]
hw = np.diag(Hg)
OUT["weights_of_ad_h_gamma_on_248"] = dict(sorted(Counter(np.rint(np.diag(Hexp)).astype(int).tolist()).items()))
even_mask = np.array([(gp[i] % 2 == 0) for i in range(240)] + [True] * 8); odd_idx = np.where(~even_mask)[0]; even_idx = np.where(even_mask)[0]
OUT["dim_even_odd"] = [int(even_mask.sum()), int((~even_mask).sum())]
OUT["odd_weights_under_h_gamma"] = dict(sorted(Counter(gp[odd_idx].tolist()).items()))
# centraliser of the A1 in e8
Cm = np.vstack([Eg, Fg, Hg])           # 744 x 248
sv = np.linalg.svd(Cm, compute_uv=False); dimC = int((sv < 1e-9).sum()) + (248 - len(sv))
OUT["dim_centraliser_of_A1_gamma"] = dimC
U_, S_, Vt_ = np.linalg.svd(Cm); Cb = Vt_[np.sum(S_ > 1e-9):].T      # basis of the centraliser (E7)
Ab = np.zeros((248, 3)); Ab[gam_i, 0] = 1; Ab[neg_i, 1] = 1
Hvec = np.zeros(248); Hvec[240:] = np.linalg.solve(CM.astype(float), (CM @ gvec).astype(float)) if False else gvec    # gamma-check = gamma in simple-coroot coordinates
Ab[:, 2] = Hvec
OUT["h_gamma_element_ad_matches"] = float(np.abs(ADm(Hvec) - Hexp).max())
both = np.concatenate([Cb, Ab], axis=1)
OUT["rank_E7_plus_A1"] = int(np.linalg.matrix_rank(both, tol=1e-8))
evenb = np.eye(248)[:, even_idx]
OUT["E7_plus_A1_equals_even_part_residual"] = float(np.abs(both @ np.linalg.lstsq(both, evenb, rcond=None)[0] - evenb).max())
# E7 simple: centraliser derived algebra dimension
brC = np.array([ADm(Cb[:, i]) @ Cb[:, j] for i in range(Cb.shape[1]) for j in range(i + 1, min(i + 40, Cb.shape[1]))]).T
OUT["E7_bracket_closed_in_E7_residual(sample)"] = float(np.abs(brC - Cb @ np.linalg.lstsq(Cb, brC, rcond=None)[0]).max())
OUT["E7_commutes_with_A1_residual"] = float(max(np.abs(Eg @ Cb).max(), np.abs(Fg @ Cb).max(), np.abs(Hg @ Cb).max()))
# E7 rank: roots of E7 = roots orthogonal to gamma (126); dim = 126 + 7 = 133
OUT["roots_orthogonal_to_gamma"] = int((gp == 0).sum()); OUT["dim_E7_from_roots"] = int((gp == 0).sum()) + 7
# Casimir on odd part
odd_cols = np.eye(248)[:, odd_idx]
Cas = Eg @ Fg + Fg @ Eg + Hg @ Hg / 2
OUT["casimir_on_odd_part_residual_to_3/2"] = float(np.abs(Cas @ odd_cols - 1.5 * odd_cols).max())
OUT["casimir_on_even_part_E7_residual_to_0"] = float(np.abs(Cas @ Cb).max())
OUT["casimir_on_A1_adjoint_residual_to_4"] = float(np.abs(Cas @ Ab - 4 * Ab).max())
OUT["odd_part_h_eigenvalues_pm1_each"] = [int((gp[odd_idx] == 1).sum()), int((gp[odd_idx] == -1).sum())]
# I, J, K
Io = (Eg - Fg); Jo = 1j * Hg; Ko = Io @ Jo
sub = lambda Mx: Mx[np.ix_(odd_idx, odd_idx)]
I_, J_, K_ = sub(Io), sub(Jo), sub(Ko)
Id = np.eye(len(odd_idx))
OUT["odd_part_preserved_by_A1"] = float(np.abs(Eg @ odd_cols - odd_cols @ (sub(Eg))).max())
OUT["quaternion_residuals_I2,J2,K2,IJ-K,JK-I,KI-J"] = [float(np.abs(I_ @ I_ + Id).max()), float(np.abs(J_ @ J_ + Id).max()), float(np.abs(K_ @ K_ + Id).max()),
                                                      float(np.abs(I_ @ J_ - K_).max()), float(np.abs(J_ @ K_ - I_).max()), float(np.abs(K_ @ I_ - J_).max())]
OUT["K_equals_-i_ad(e+f)_on_odd_residual"] = float(np.abs(K_ + 1j * sub(Eg + Fg)).max())
OUT["quaternionic_dimension_112/4"] = 112 // 4
# grading: odd x odd -> even etc, on random vectors and on all root pairs with root sum
rr = np.random.default_rng(1)
va = np.zeros(248); va[odd_idx] = rr.normal(size=112); vb = np.zeros(248); vb[odd_idx] = rr.normal(size=112); ve = np.zeros(248); ve[even_idx] = rr.normal(size=136)
oo = ADm(va) @ vb; eo = ADm(ve) @ va; ee = ADm(ve) @ (np.eye(248)[:, even_idx] @ rr.normal(size=136))
OUT["[odd,odd]_odd_component_norm"] = float(np.abs(oo[odd_idx]).max()); OUT["[even,odd]_even_component_norm"] = float(np.abs(eo[even_idx]).max()); OUT["[even,even]_odd_component_norm"] = float(np.abs(ee[odd_idx]).max())
OUT["[odd,odd]_even_component_norm_nonzero"] = float(np.abs(oo[even_idx]).max())
cnt = 0; okp = 0
for a in odd_idx:
    if a >= 240: continue
    for bb in odd_idx:
        if bb >= 240 or bb <= a: continue
        s_ = e8.add(roots[a], roots[bb])
        if s_ in idx:
            cnt += 1; okp += int(gp[idx[s_]] % 2 == 0)
OUT["pairs_of_odd_roots_whose_sum_is_a_root_and_that_sum_is_even"] = [cnt, okp]
# the other Z2 grading (D8) and the count of the classes: Lambda/2Lambda
def even_roots_for(xv): return int(sum(1 for i in range(240) if (R[i] @ CM @ xv) % 2 == 0))
ortho = [i for i in range(240) if gp[i] == 0]
r2 = R[ortho[0]]; xs = gvec + r2
OUT["even_roots_for_norm2_class_(gamma)_and_dim"] = [even_roots_for(gvec), even_roots_for(gvec) + 8]
OUT["even_roots_for_norm4_class_(gamma+orthogonal_root)_and_dim"] = [even_roots_for(xs), even_roots_for(xs) + 8, ipv(xs, xs)]
OUT["Lambda_mod_2Lambda_classes_norm2_norm4_zero"] = [120, 135, 1, "120+135+1=256 (by hand: 240/2, 2160/16)"]
say("item 4 done")
# ---------- item 2: who flips; old labels (KIND) and the tick's own frame (run 1826)
odd_roots = [i for i in range(240) if gp[i] % 2 != 0]
OUT["n_odd_roots"] = len(odd_roots)
OUT["old_labels_KIND_of_the_112_odd"] = dict(Counter(KIND[roots[i]] for i in odd_roots)); OUT["old_labels_KIND_of_the_128_even"] = dict(Counter(KIND[roots[i]] for i in range(240) if gp[i] % 2 == 0))
OUT["old_labels_CLASS_names_of_odd(coarse)"] = dict(Counter(CLASS[roots[i]].split("[")[0].lstrip("-") for i in odd_roots))
T3old = np.array([(R[i] @ CM @ np.eye(8, dtype=np.int64)[1]) / 2 for i in range(240)])     # <alpha, alpha_2>/2 (old weak isospin T3 = v1 - v3/2)
chk = [Fr(int(roots[i][1])) - Fr(int(roots[i][3]), 2) for i in range(240)]
OUT["old_T3_equals_<alpha,alpha_2>/2"] = bool(all(float(chk[i]) == T3old[i] for i in range(240)))
oldd = {i for i in range(240) if abs(T3old[i]) == 0.5}
OUT["old_weak_doublets_count"] = len(oldd); OUT["overlap_old_weak_doublets_with_the_112_odd"] = len(oldd & set(odd_roots))
OUT["old_matter_(128)_in_odd"] = int(sum(1 for i in odd_roots if roots[i] in MATTER)); OUT["old_matter_(128)_total"] = int(sum(1 for r_ in roots if r_ in MATTER))
OUT["old_matter_split_by_odd_parity_of_old_names"] = dict(Counter((roots[i] in MATTER, KIND[roots[i]]) .__str__() for i in odd_roots))
# tick frame
ns = {"__name__": "x1826", "__file__": "<local-path>"}
s1826 = open("<local-path>").read().split("\ndef so10_analysis")[0]
exec(s1826, ns)
D = ns["build"](ns["LEAN"]); L = ns["labels_of"](D); kind1826 = ns["kind"]
R26 = ns["R"]
OUT["run1826_W_equals_run1837_W"] = bool((np.array(D["Wm"], dtype=np.int64) == W).all() or (np.array(D["Wm"], dtype=np.int64) == W.T).all())
m26 = {}
for l in L:
    r26 = tuple(int(x) for x in R26[l["r"]]); m26[idx[r26]] = l
OUT["run1826_roots_same_coordinates"] = len(m26) == 240
OUT["tick_frame_gamma_is_c3_minus_c4"] = bool((np.array(D["cs"][3]) - np.array(D["cs"][4]) == 5 * np.array(gvec)).all() or (np.array(D["cs"][3]) - np.array(D["cs"][4]) == -5 * np.array(gvec)).all())
tf_odd = Counter(); tf_even = Counter(); wk_odd = Counter(); wk_even = Counter(); ok_wk = True
for i in range(240):
    l = m26[i]; k = kind1826(l); od = gp[i] % 2 != 0
    (tf_odd if od else tf_even)[(k, int(l["f"]))] += 1
    (wk_odd if od else wk_even)[l["wk"]] += 1
    ok_wk &= (od == (l["wk"] == "2"))
OUT["tick_frame_odd_iff_weak_doublet(T3'=+-1/2)"] = bool(ok_wk)
OUT["tick_frame_kinds_(kind,f)_of_the_112_odd"] = {str(k): v_ for k, v_ in sorted(tf_odd.items(), key=str)}
OUT["tick_frame_kinds_(kind,f)_of_the_128_even"] = {str(k): v_ for k, v_ in sorted(tf_even.items(), key=str)}
OUT["tick_frame_weak_label_counts_odd,even"] = [dict(wk_odd), dict(wk_even)]
OUT["tick_frame_odd_by_|f|"] = dict(sorted(Counter(abs(int(m26[i]["f"])) for i in odd_roots).items()))
OUT["tick_frame_odd_by_kind"] = dict(Counter(kind1826(m26[i]) for i in odd_roots))
say("item 2 done")
# ---------- item 5: the hub-less turn H (arms' reflections, hub left out, outward orientation of the project's order)
def mat_of_word(wd): 
    Mx = np.eye(8, dtype=np.int64)
    for i in wd: Mx = Sm[i] @ Mx          # first applied first
    return Mx
def lift_of_word(wd, signs=None):
    Mx = np.eye(248)
    for k, i in enumerate(wd): Mx = (NS[i] if (signs is None or signs[k] > 0) else np.linalg.inv(NS[i])) @ Mx
    return Mx
hub = 3; orderH = [i for i in [3, 1, 2, 4, 0, 5, 6, 7] if i != hub]     # project's outward order without the hub (nodes 2,3,5,1,6,7,8 as indices 1,2,4,0,5,6,7)
HW = mat_of_word(orderH)
Hp = [np.eye(8, dtype=np.int64)]
for _ in range(60): Hp.append(HW @ Hp[-1])
ordH = next(k for k in range(1, 61) if (Hp[k] == np.eye(8, dtype=np.int64)).all()); OUT["H_order_on_labels"] = ordH
al2 = np.eye(8, dtype=np.int64)[1]
OUT["H15_equals_reflection_in_alpha_2"] = bool((Hp[15] == Sm[1]).all())
Hh = np.rint(lift_of_word(orderH)).astype(np.int64)
HP = [np.eye(248, dtype=np.int64)]
for _ in range(60): HP.append(Hh @ HP[-1])
ordHh = next((k for k in range(1, 61) if (HP[k] == np.eye(248, dtype=np.int64)).all()), None); OUT["H_lift_order"] = ordHh
Hd = np.diag(HP[30]) if (HP[30] == np.diag(np.diag(HP[30]))).all() else None
gp2 = R @ CM @ al2
OUT["H_lift_30th_power_is_(-1)^<alpha,alpha_2>_on_roots_1_on_h"] = bool(Hd is not None and (Hd[:240] == (-1) ** (gp2 % 2)).all() and (Hd[240:] == 1).all())
OUT["H_sign_equals_(-1)^(2 T3_old)"] = bool(Hd is not None and all(Hd[i] == (-1) ** int(round(2 * T3old[i]) % 2) for i in range(240)))
OUT["H_flipped_by_old_T3"] = {str(k): v_ for k, v_ in Counter((str(abs(float(T3old[i]))), int(Hd[i])) for i in range(240)).items()}
OUT["H_fixed_line_dim"] = int(8 - np.linalg.matrix_rank(HW - np.eye(8)))
# H sign: flipped kinds in old labels (the weak doublets): by KIND
OUT["H_flipped_old_kinds"] = dict(Counter(KIND[roots[i]] for i in range(240) if Hd[i] == -1))
OUT["H_flipped_count"] = int((Hd[:240] == -1).sum())
say("item 5 done")
# the lifted mirror: n_gamma order four
ngam = None
# n_gamma = exp(ad e) exp(-ad f) exp(ad e)  with e = E_gamma, f = E_-gamma
ngam = expm_nil(Eg) @ expm_nil(-Fg) @ expm_nil(Eg); ngam_r = np.rint(ngam); OUT["n_gamma_integral_residual"] = float(np.abs(ngam - ngam_r).max())
n2 = ngam_r @ ngam_r; n4 = n2 @ n2
OUT["n_gamma_order_is_4"] = bool((n4 == np.eye(248)).all() and not (n2 == np.eye(248)).all())
OUT["n_gamma_squared_equals_w30"] = bool((n2.astype(np.int64) == P30).all())
OUT["n_gamma_acts_on_h_as_s_gamma"] = bool((ngam_r[240:, 240:].astype(np.int64) == (np.eye(8, dtype=np.int64) - np.outer(gvec, CM @ gvec))).all())
# does W^15 lifted (w^^15) differ from n_gamma by a torus element? w^15 ~ n_gamma * t
w15 = P[15]; ratio = np.linalg.solve(ngam_r, w15.astype(float)) if False else np.linalg.inv(ngam_r) @ w15
OUT["w^15_vs_n_gamma_ratio_is_diagonal_(torus)_residual"] = float(np.abs(ratio - np.diag(np.diag(ratio))).max())
OUT["w^15_n_gamma^-1_phases_on_roots_values"] = sorted(set(np.rint(np.diag(ratio)[:240]).astype(int).tolist()))
say("mirror done")
# ---------- item 1: the affine Tits lift of the tick on the loop algebra, E_alpha t^n
hts = [int(R[i].sum()) for i in range(240)]; th_i = int(np.argmax(hts)); thv = R[th_i]; mth_i = idx[tuple(int(-x) for x in roots[th_i])]
OUT["theta_coords"] = thv.tolist(); OUT["<theta,alpha_j>"] = (CM @ thv).tolist()
# sl2 triple convention for -theta
Em, Ep = ad[mth_i], ad[th_i]; Hm = Em @ Ep - Ep @ Em
OUT["[E_-theta,E_theta]_acts_as_<alpha,-theta>_residual"] = float(np.abs(np.diag(Hm)[:240] - (R @ CM @ (-thv))).max())
def series(A, sgn, m=6):    # terms A^k/k! for the shifts
    out = [np.eye(248)]; term = np.eye(248)
    for k in range(1, m + 1): term = term @ A / k; out.append(term.copy())
    return out
EE = series(Em, 1); FF = series(-Ep, 1)
def apply_series(vecs, ser, step):          # vecs: dict n -> vector ; shift by step per power
    out = {}
    for n_, v_ in vecs.items():
        for k, Mk_ in enumerate(ser):
            w_ = Mk_ @ v_
            if np.abs(w_).max() > 1e-12: out[n_ + step * k] = out.get(n_ + step * k, 0) + w_
    return out
tab0 = {}
for b_ in range(240):
    e_ = np.zeros(248); e_[b_] = 1; st = {0: e_}
    st = apply_series(st, EE, +1); st = apply_series(st, FF, -1); st = apply_series(st, EE, +1)
    st = {n_: v_ for n_, v_ in st.items() if np.abs(v_).max() > 1e-9}
    assert len(st) == 1, (b_, len(st)); n_, v_ = next(iter(st.items()))
    nz = np.where(np.abs(v_) > 1e-9)[0]; assert len(nz) == 1 and nz[0] < 240 and abs(abs(v_[nz[0]]) - 1) < 1e-9
    tab0[b_] = (int(nz[0]), int(np.sign(v_[nz[0]])), int(n_))
OUT["n0_finite_part_is_s_theta"] = all(R[tab0[b_][0]].tolist() == (R[b_] - (R[b_] @ CM @ thv) * thv).tolist() for b_ in range(240))
OUT["n0_shift_equals_<beta,theta>"] = all(tab0[b_][2] == int(R[b_] @ CM @ thv) for b_ in range(240))
OUT["n0_shift_sign_check_alt_(minus)"] = all(tab0[b_][2] == -int(R[b_] @ CM @ thv) for b_ in range(240))
# tables for n_i (i<8): from NS
def tab_of_finite(i):
    Nn = NS[i][:240, :240]; pm = np.zeros(240, dtype=int); sg = np.zeros(240, dtype=int)
    for b_ in range(240):
        nz = np.where(Nn[:, b_] != 0)[0]; assert len(nz) == 1; pm[b_] = nz[0]; sg[b_] = int(Nn[nz[0], b_])
    return pm, sg, np.zeros(240, dtype=int)
GT = [tab_of_finite(i) for i in range(8)]
pm0 = np.array([tab0[b_][0] for b_ in range(240)]); sg0 = np.array([tab0[b_][1] for b_ in range(240)]); sh0 = np.array([tab0[b_][2] for b_ in range(240)])
GT.append((pm0, sg0, sh0))
def inv_tab(t_):
    pm, sg, sh = t_; ipm = np.zeros(240, dtype=int); isg = np.zeros(240, dtype=int); ish = np.zeros(240, dtype=int)
    for b_ in range(240): ipm[pm[b_]] = b_; isg[pm[b_]] = sg[b_]; ish[pm[b_]] = -sh[b_]
    return ipm, isg, ish
GTi = [inv_tab(t_) for t_ in GT]
def step(state, t_):
    bt, sgn, sh = state; pm, sg, shf = t_
    return pm[bt], sgn * sg[bt], sh + shf[bt]
def comp(tlist, state):
    for t_ in tlist: state = step(state, t_)
    return state
base = (np.arange(240), np.ones(240, dtype=int), np.zeros(240, dtype=int))
# Tits relations on real root vectors: braid and commutation, for the nine
EDG = [(0, 2), (2, 3), (3, 1), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]
adjs = set(EDG) | {(b_, a_) for a_, b_ in EDG}
bad = 0; chkn = 0
for a_ in range(9):
    for b_ in range(a_ + 1, 9):
        x = comp([GT[a_], GT[b_]], base); y = comp([GT[b_], GT[a_]], base)
        if (a_, b_) in adjs:
            x3 = comp([GT[a_], GT[b_], GT[a_]], base); y3 = comp([GT[b_], GT[a_], GT[b_]], base); eq = all((u == v).all() for u, v in zip(x3, y3))
        else: eq = all((u == v).all() for u, v in zip(x, y))
        bad += int(not eq); chkn += 1
OUT["tits_relations_braid_or_commute_on_real_root_vectors_failures_of_36"] = bad
sq = comp([GT[0], GT[0]], base); OUT["n_i^2_is_(-1)^<alpha,alpha_i>_on_roots"] = bool(all(((sq[1] == (-1) ** (R @ CM @ np.eye(8, dtype=np.int64)[0] % 2)).all(),)))
orders = {"outward_(project)": [3, 1, 2, 4, 0, 5, 6, 7, 8], "storey_0..8": list(range(9)), "reverse_8..0": list(range(8, -1, -1)), "bipartite_(batch7)": [8, 0, 3, 5, 7, 1, 2, 4, 6]}
affine = {}
rngc = np.random.default_rng(7)
for nm, od in orders.items():
    # sign choices 2^9
    pats = Counter(); kinds = Counter(); shifts_ok = True; ret_ok = True; kref = None
    for eps in itertools.product((1, -1), repeat=9):
        tl = [GT[i] if eps[i] > 0 else GTi[i] for i in od]
        st = base
        for _ in range(30): st = comp(tl, st)
        ret_ok &= bool((st[0] == np.arange(240)).all())
        kk_ = st[2]
        if kref is None: kref = kk_.copy()
        shifts_ok &= bool((kk_ == kref).all())
        sgn = st[1]
        par = (-1) ** (kk_ % 2)
        cls = "(-1)^k" if (sgn == par).all() else ("+1" if (sgn == 1).all() else "other")
        kinds[cls] += 1; pats[tuple(sgn.tolist())] += 1
        if eps == (1,) * 9: s_plain = sgn.copy(); k_plain = kk_.copy(); cl_plain = cls
    # translation vs finite b: k = +-f ?
    fk = None
    if nm.startswith("outward"): fk = ["k=f" if (k_plain == fvals).all() else ("k=-f" if (k_plain == -fvals).all() else "other")]
    affine[nm] = {"standard_lift_all_n_i_plain": {"returns": True, "s_class_vs_(-1)^k": cl_plain, "k_histogram": dict(sorted(Counter(k_plain.tolist()).items())), "k_vs_f": fk},
                  "over_512_choices_n_i_or_n_i^-1": {"classes": dict(kinds), "n_distinct_sign_patterns": len(pats), "shift_k_independent_of_choice": shifts_ok, "all_return": ret_ok}}
OUT["affine_tick_30th_power_on_E_alpha_t^n"] = affine
OUT["affine_note"] = "T^30 (E_alpha t^n) = s(alpha) E_alpha t^(n+k(alpha)); class '(-1)^k' means s(alpha) = (-1)^k(alpha) for all 240; 'k' is the frame shift"
say("affine done")
# which sign choices give +1? test linearity over Z2 in the set S of inverted nodes; weights w_i found from single flips
od = orders["outward_(project)"]
def plus_of(eps):
    tl = [GT[i] if eps[i] > 0 else GTi[i] for i in od]; st = base
    for _ in range(30): st = comp(tl, st)
    return bool((st[1] == 1).all())
wts = []
for i in range(9):
    e_ = [1] * 9; e_[i] = -1; wts.append(int(plus_of(e_)))
lin_ok = True
for eps in itertools.product((1, -1), repeat=9):
    lin_ok &= (plus_of(eps) == (sum(wts[i] for i in range(9) if eps[i] < 0) % 2 == 1))
OUT["single_inversion_of_node_i_gives_+1_(0-based nodes in the 9)"] = wts
OUT["sign_is_+1_iff_an_odd_number_of_the_nodes_with_w=1_are_inverted_(linear_mod_2,_all_512_checked)"] = bool(lin_ok)
f_nodes = [int(g[i]) for i in range(8)] + [-int(thv @ CM @ bint)]
OUT["pairings_of_b_with_the_nine_affine_simple_roots"] = f_nodes
say("rule done")
# ---------- item 3: g(gamma) for all 256 orders
ns4 = {"__name__": "x1804", "__file__": "<local-path>"}
s4 = open("<local-path>").read().split("\n# ---------------- 1. carriers")[0]
import io, contextlib
with contextlib.redirect_stdout(io.StringIO()): exec(s4, ns4)
R8 = ns4["R8"]; OUT["run1780_roots_same_set_as_lib_roots"] = set(tuple(int(x) for x in r) for r in R8) == set(roots)
Tv = np.array([int(x) for x in ns4["Tvec"]]); OUT["Tvec_pairings_with_nodes"] = (CM @ Tv).tolist()
tau = ns4["tau"]; nn = ns4["n"]; gfun = ns4["g"]; ext = ns4["ext"]; Fr4 = ns4["Fr"]
carriers = {tuple(int(x) if x.denominator == 1 else None for x in ns4["lin"]((1, tau[j]), (-1, tau[k]))[:8]) for j in range(4) for k in range(4) if j != k}
OUT["carriers_are_integral_E8_roots_count"] = [len(carriers), all(c_ is not None and None not in c_ and c_ in set(roots) for c_ in carriers)]
steps = {tuple(ns4["lin"]((1, nn[a]), (-1, nn[c_]))) for a in range(4) for c_ in range(4) if a != c_}
rows = []; summ = Counter(); gimgs = Counter(); gnorm = Counter()
for bits in itertools.product((0, 1), repeat=8):
    od_ = order_of(bits); cols_ = tick_matrix(od_)
    Wc_ = []
    for j in range(8):
        v_ = tuple(int(i == j) for i in range(8)); t_ = apply_cols(cols_, stack.of_pair(v_, 0)); Wc_.append(stack.w_of(t_))
    Wo = np.array([[Wc_[j][i] for j in range(8)] for i in range(8)], dtype=np.int64)
    W15 = np.linalg.matrix_power(Wo, 15)
    gl_ = [i for i in range(240) if (W15 @ R[i] == -R[i]).all()]
    assert len(gl_) == 2
    for gi in gl_[:1]:
        gv = tuple(int(x) for x in R[gi])
        incar = gv in carriers or tuple(-x for x in gv) in carriers
        img = gfun(ext(gv)); isstep = tuple(img) in steps or tuple(-x for x in img) in steps
        cc, e8part = ns4["dec"](img)
        summ[(incar, isstep)] += 1
        gimgs[(tuple(str(x) for x in cc), tuple(str(x) for x in e8part))] += 1
        gnorm[str(ns4["ip"](img, img))] += 1
OUT["g_gamma_all_256_orders_(gamma_is_a_carrier, g(gamma)_is_a_step n_i-n_j)_counts"] = {str(k): v_ for k, v_ in summ.items()}
OUT["g_gamma_norms_E12_form"] = dict(gnorm)
OUT["g_gamma_distinct_images_(c_links, E8_part)"] = len(gimgs)
ex = next(iter(gimgs.items())); OUT["g_gamma_example_(c_links_E8part_count)"] = [list(ex[0][0]), list(ex[0][1]), ex[1]]
# project's order
gv0 = tuple(int(x) for x in gvec); img0 = gfun(ext(gv0)); c0, e0 = ns4["dec"](img0)
OUT["g_gamma_project_order"] = {"gamma": list(gv0), "link_coefficients": [str(x) for x in c0], "E8_part": [str(x) for x in e0], "norm": str(ns4["ip"](img0, img0)), "is_step": tuple(img0) in steps or tuple(-x for x in img0) in steps, "classify": ns4["classify"](img0)}
# how g acts on the odd set: how many odd roots go to roots with zero link part
say("item 3 done")
json.dump(OUT, open(os.path.join(HERE, "results.json"), "w"), indent=1, default=str)
