"""Item 2: the frame of H against the old labels; (6Y, h) tables; flipped-five comparison."""
from lib1829 import *
RES2 = {}
def T3(v): return Fr(int(v[1])) - Fr(int(v[3]), 2)                       # charges.weak
def Yold(v): return Fr(int(v[4])) - Fr(5, 6) * int(v[3])                 # charges.hyper_A
def Qold(v): return T3(v) + Yold(v)
def BLold(v): return Fr(int(v[5])) - Fr(2, 3) * int(v[3])                # the SO(10) B-L (lh.BLv), as a form on the roots
# check against lib_hinge
for r in lh.ROOTS[:20]:
    assert fip(r, lh.BLv) == BLold(r) and fip(r, lh.Yv) == Yold(r)
h = lambda v: int(v[3])                                                  # hub level = <omega_4, v>
# (a) h - 6Y = 6 <alpha, gamma0> on all 240
RES2["h_minus_6Y_equals_6_pair_gamma0_all240"] = all(h(r) - 6 * Yold(r) == 6 * ip8(r, gamma0) for r in R)
Sg0 = refl_r(gamma0)
RES2["6Y_vector_equals_s_gamma0_omega4"] = None
# 6Y as a vector: the Cartan vector Yv (lh) times 6, compared with s_gamma0 omega4 in root coordinates
Yvec = tuple(Fr(t) for t in lh.Yv)
s_om = tuple(int(t) for t in Sg0 @ omega4)
RES2["6Yv_in_root_coords"] = [str(6 * t) for t in Yvec]; RES2["s_gamma0_omega4"] = list(s_om)
RES2["6Yv_equals_s_gamma0_omega4"] = all(6 * Yvec[i] == s_om[i] for i in range(8))
# the joint histogram (6Y, h) over 240 and 6Y - h
RES2["joint_6Y_h"] = {str(k): v for k, v in sorted(Counter((int(6 * Yold(r)), h(r)) for r in R).items())}
RES2["h_minus_6Y_hist"] = dict(Counter(int(h(r) - 6 * Yold(r)) for r in R))
# (b) literal comparison of the three label pieces
colour_old = frozenset(i for i in range(NR) if all(R[i][j] == 0 for j in range(8) if j not in (0, 2)))
weak_old = frozenset(i for i in range(NR) if all(R[i][j] == 0 for j in range(8) if j != 1))
H0 = mp([2, 3, 5, 1, 6, 7, 8])
RES2["colour_roots_equal_old_A2"] = (kernel_roots(H0, 3) == colour_old)
RES2["weak_roots_equal_old_A1"] = (kernel_roots(H0, 2) == weak_old)
# same labels: H's 3-clock weights = old colour weights (pairing with nodes 1, 3) because the A2 is literally the same; the day reading h/6.
# (c) the old sixteen in four copies: member by member
NM = lh.NAME_MAP
copy1 = [v for v in lh.COPIES[1]]
members = []
for v in copy1:
    nm = NM[v][0]
    members.append(v)
members.sort(key=lambda v: (NM[v][0], fip(v, lh.N1), fip(v, lh.N3)))
tab = []
for v in members:
    row = dict(name=NM[v][0], colour=(int(ip8(v, I8[0])), int(ip8(v, I8[2]))), T3=str(T3(v)), Y=str(Yold(v)), Q=str(Qold(v)), BL=str(BLold(v)), copies={})
    for c in (1, 2, 3, 4):
        w = lh.shift_copy(v, c); assert NM[w] == (NM[v][0], c)
        row["copies"][c] = dict(root=tuple(int(t) for t in w), sixY=int(6 * Yold(w)), h=h(w), Qh=str(T3(w) + Fr(h(w), 6)), Y_same=(Yold(w) == Yold(v)), BL_same=(BLold(w) == BLold(v)),
                                  v6=int(w[5]))
    tab.append(row)
RES2["sixteen_table"] = tab
RES2["copies123_same_h_member_by_member"] = all(r["copies"][1]["h"] == r["copies"][2]["h"] == r["copies"][3]["h"] for r in tab)
RES2["copy4_h_minus_copy1_h"] = dict(Counter(r["copies"][4]["h"] - r["copies"][1]["h"] for r in tab))
RES2["Y_same_in_all_four_copies"] = all(r["copies"][c]["Y_same"] for r in tab for c in (1, 2, 3, 4))
RES2["BL_same_in_all_four_copies"] = all(r["copies"][c]["BL_same"] for r in tab for c in (1, 2, 3, 4))
# summary by name: (6Y, h) copies 1-3 and 4, Q, Qh = T3 + h/6
summ = {}
for r in tab:
    nm = r["name"]; c1 = r["copies"][1]; c4 = r["copies"][4]
    summ.setdefault(nm, []).append((c1["sixY"], c1["h"], c4["h"], r["Q"], c1["Qh"], c4["Qh"], r["T3"]))
RES2["summary_by_name"] = {nm: sorted(set(v)) for nm, v in summ.items()}
# (d) the fit h/6 = a Y + c (B-L) + d_copy over the sixteen of each copy (exact linear solve), and over all 64 with a copy offset
def fit(rows):
    a, c, d = sp.symbols("a c d")
    eqs = [sp.Eq(a * sp.Rational(r["Y"]) + c * sp.Rational(r["BL"]) + d, sp.Rational(r["h"], 6)) for r in rows]
    return sp.solve(eqs, [a, c, d], dict=True)
fits = {}
for cpy in (1, 2, 3, 4):
    rows = [dict(Y=r["Y"], BL=r["BL"], h=r["copies"][cpy]["h"]) for r in tab]
    fits[cpy] = [{str(k): str(v) for k, v in s.items()} for s in fit(rows)]
RES2["fit_h6_aY_cBL_d_per_copy"] = fits
# same with Y only (c = 0) and with B-L only (a = 0), no intercept
def fit0(rows, use):
    a, c = sp.symbols("a c")
    eqs = []
    for r in rows:
        lhs = (a * sp.Rational(r["Y"]) if "Y" in use else 0) + (c * sp.Rational(r["BL"]) if "BL" in use else 0)
        eqs.append(sp.Eq(lhs, sp.Rational(r["h"], 6)))
    return [{str(k): str(v) for k, v in s.items()} for s in sp.solve(eqs, [a, c], dict=True)]
rows1 = [dict(Y=r["Y"], BL=r["BL"], h=r["copies"][1]["h"]) for r in tab]
RES2["fit_no_intercept_Y_and_BL_copy1"] = fit0(rows1, ("Y", "BL")); RES2["fit_no_intercept_Y_only_copy1"] = fit0(rows1, ("Y",))
# exact relation: h = (3/2)(v6 - B-L) on all 240 roots with BL = v6 - (2/3) v4 -> trivial identity
RES2["h_equals_3_over_2_times_v6_minus_BL_all240"] = all(Fr(h(r)) == Fr(3, 2) * (int(r[5]) - BLold(r)) for r in R)
# (e) Q_h = T3 + h/6 against Q on the sixteen: counts per copy
RES2["Qh_equals_Q_members_copy1_of_16"] = sum(1 for r in tab if r["Q"] == r["copies"][1]["Qh"])
RES2["Qh_equals_Q_members_copy4_of_16"] = sum(1 for r in tab if r["Q"] == r["copies"][4]["Qh"])
# the three SO(10)-type facts: which of the 240 are in the still five / old D5
RES2["tabulated_charges_of_still_five_roots"] = None
if __name__ == "__main__":
    for k, v in RES2.items():
        if k not in ("sixteen_table",): print(k, "=", v)
    for r in tab: print(r["name"], r["colour"], "T3", r["T3"], "Y", r["Y"], "BL", r["BL"], "Q", r["Q"], [(c, r["copies"][c]["sixY"], r["copies"][c]["h"], r["copies"][c]["Qh"]) for c in (1, 2, 3, 4)])
