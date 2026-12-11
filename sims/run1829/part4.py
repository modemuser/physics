"""Item 4: T_H = g T g^-1, the conjugate tick with the hub-less turn as linear part."""
from lib1829 import *
from part1 import H16, H0, A4l, Hs
RES4 = {}
# --- the project's tick: linear part W = s_theta c_8 and its day vector b
c8 = mp([4, 2, 3, 5, 1, 6, 7, 8])
Sth = refl_r(THETA)
W = Sth @ c8
cols = []
for i in range(8):
    z, hh = NS["e8part"](Mc @ NS["asI"](NS["e"](i + 1)))
    cols.append(z)
W_from_Mc = np.array(cols, dtype=np.int64).T
RES4["W_equals_s_theta_c8_and_the_E9_tick_linear_part"] = bool((W == W_from_Mc).all())
bI = NS["bI"][:8].astype(np.int64)
RES4["b"] = bI.tolist(); RES4["W_fixes_b"] = bool((W @ bI == bI).all()); RES4["b_norm"] = ip8(bI, bI)
# --- g_0: reflect b to the dominant chamber (omega_4), recording the word (applied first -> last)
def to_dominant(v):
    v = np.array(v, dtype=np.int64); word = []
    while True:
        pr = C8 @ v
        neg = [k for k in range(8) if pr[k] < 0]
        if not neg: return v, word
        k = neg[0]; v = Sk8[k + 1] @ v; word.append(k + 1)
dom, w0 = to_dominant(bI)
RES4["b_dominant_is_omega4"] = bool((dom == omega4).all()); RES4["g0_word_length"] = len(w0)
g0 = mp(w0)
assert (g0 @ bI == omega4).all()
Warm = g0 @ W @ np.rint(np.linalg.inv(g0)).astype(np.int64)
RES4["g0Wg0inv_fixes_omega4"] = bool((Warm @ omega4 == omega4).all())
# --- W(L) = <s1,s2,s3,s5,s6,s7,s8> with words
gens = [1, 2, 3, 5, 6, 7, 8]
WL = {I8.tobytes(): (I8.copy(), [])}; fr = [I8.copy()]
while fr:
    nf = []
    for M in fr:
        wd = WL[M.tobytes()][1]
        for k in gens:
            Q = Sk8[k] @ M
            if Q.tobytes() not in WL: WL[Q.tobytes()] = (Q, [k] + wd); nf.append(Q)    # wd is the word as 'matrix product left to right'
    fr = nf
RES4["W_L_order"] = len(WL)
# word convention in WL: M = S_{w[0]} S_{w[1]} ... ; applied right to left
def mat_of_left_word(wd):
    M = I8.copy()
    for k in wd: M = M @ Sk8[k]
    return M
hm = None
for key, (Mh, wd) in WL.items():
    if ((Mh @ Warm @ np.rint(np.linalg.inv(Mh)).astype(np.int64)) == H0).all():
        hm = (Mh, wd); break
RES4["found_h_in_W_L"] = hm is not None
# full conjugator g = h g0 ; word (left-to-right product): word_h + reversed order for g0 (g0 = mp(w0) = S_{w0[-1]} ... S_{w0[0]})
word_g = hm[1] + list(reversed(w0))            # g = S_{word_g[0]} S_{word_g[1]} ...  (left-to-right product)
def P12(wd):   # 12x12 left-to-right product
    M = np.eye(12, dtype=np.int64)
    for k in wd: M = M @ Sm[k]
    return M
G = P12(word_g); Ginv = P12(list(reversed(word_g)))
assert (G @ Ginv == np.eye(12, dtype=np.int64)).all()
g8 = np.rint(G[:8, :8]).astype(np.int64)
RES4["g_word_length"] = len(word_g)
RES4["g_W_ginv_equals_H0"] = bool((g8 @ W @ np.rint(np.linalg.inv(g8)).astype(np.int64) == H0).all())
RES4["g_b_is_omega4"] = bool((g8 @ bI == omega4).all())
# G block form: G maps E8 part to itself and fixes the E12 links n_j
n_int = NS["n_int"]
RES4["g_fixes_links_n_j"] = all((G @ x == x).all() for x in n_int)
RES4["g_fixes_delta"] = bool((G @ NS["delta0"] == NS["delta0"]).all())
TH = G @ Mc @ Ginv
# nine reflections of T_H: g(alpha_i), i = 1..8, and delta - g(theta) at frame 1
refl9 = []
for i in range(8):
    v = G @ np.eye(12, dtype=np.int64)[i]; z, fr_ = NS["e8part"](v)
    refl9.append((i + 1, tuple(int(t) for t in z), int(fr_)))
v9 = G @ np.eye(12, dtype=np.int64)[8]; z9, f9 = NS["e8part"](v9)
refl9.append((9, tuple(int(t) for t in z9), int(f9)))
def old_name(z):
    c = lh.classify_root(z)
    return c
tab9 = []
for (i, z, fr_) in refl9:
    r = np.array(z)
    tab9.append(dict(node=i, root_E8=z, frame=fr_, old_class=old_name(z), colour=(ip8(r, I8[0]), ip8(r, I8[2])), weak=ip8(r, I8[1]),
                     Y=str(Fr(int(r[4])) - Fr(5, 6) * int(r[3])), h=int(r[3]), height=int(r.sum())))
RES4["T_H_nine_reflections"] = tab9
# T_H as product of the nine reflections in g(alpha_i): check
def refl12(v):
    vv = np.asarray(v, dtype=np.int64); return np.eye(12, dtype=np.int64) - np.outer(vv, Cn @ vv)
imgs = [G @ np.eye(12, dtype=np.int64)[i] for i in range(9)]
CW = [9, 8, 7, 6, 1, 5, 3, 2, 4]
Mprod = np.eye(12, dtype=np.int64)
for k in CW: Mprod = Mprod @ refl12(imgs[k - 1])
RES4["T_H_equals_product_of_reflections_in_g_alpha_i"] = bool((Mprod == TH).all())
# linear part of T_H on E8
colsH = []
for i in range(8):
    z, hh = NS["e8part"](TH @ NS["asI"](NS["e"](i + 1))); colsH.append(z)
WH = np.array(colsH, dtype=np.int64).T
RES4["linear_part_of_T_H_equals_H0"] = bool((WH == H0).all())
# analysis of T_H and of T with the project's tools
rT, _ = analyze((1,) * 8, Mc)
rH, _ = analyze("TH", TH)
keys = ["n1fix", "rigid", "z", "z_norm", "z_delta", "z_form_ok", "z_label", "z_pair_tau", "X_is_tau_a_minus_tau4_plus_n1", "day_translation", "b_norm", "b_delta", "b_E8", "read_E", "read_tau", "read_rho",
        "links_eq", "read_sorted", "c30_seats_shift", "cuts", "cut_first3", "c15", "stab_n", "cen_n", "stab_is_S4links", "stab_orbits", "cen_orbits", "gen_all_inL", "first_gen_all_inL", "first_each_gen",
        "seven_in_L", "per_nz", "bad_period", "w_order", "w10_order", "w10_is_F", "w10_charpoly_is_F", "w_perm_tau123", "F_commutes_c", "F_commutes_c10"]
RES4["analysis_T_project"] = {k: rT.get(k) for k in keys}
RES4["analysis_T_H"] = {k: rH.get(k) for k in keys}
# day readings explicitly
RES4["day_reading_omega4_on_tau_j"] = [str(rH["read_tau"][j]) for j in range(4)]
# stabiliser of omega_4 in the row's S7: order and orbit structure
RES4["stabiliser_of_day_vector_in_S7_T_H"] = dict(order=rH["stab_n"], orbits=rH["stab_orbits"])
RES4["stabiliser_of_day_vector_in_S7_T_project"] = dict(order=rT["stab_n"], orbits=rT["stab_orbits"])
# the first ticks: seat images (cut hits) already in analysis. Carriers: z' in old labels
zH = np.array(rH["z"])
RES4["T_H_shift_root_z_old_class"] = old_name(tuple(int(t) for t in zH))
RES4["T_H_shift_z_charges"] = dict(h=int(zH[3]), colour=(ip8(zH, I8[0]), ip8(zH, I8[2])), weak=ip8(zH, I8[1]), Y=str(Fr(int(zH[4])) - Fr(5, 6) * int(zH[3])))
zT = np.array(rT["z"])
RES4["T_shift_root_z_old_class"] = old_name(tuple(int(t) for t in zT))
RES4["g_z_equals_zH"] = bool((g8 @ zT == zH).all())
if __name__ == "__main__":
    for k, v in RES4.items():
        if k not in ("T_H_nine_reflections",): print(k, "=", v)
    for t in tab9: print(t)
