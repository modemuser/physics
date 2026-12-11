"""Run 1839: is the half day the complex unit? w^^15 on the 248, canonical J of the tick, the walk's J, second-side counts."""
import json, os, sys, time
sys.dont_write_bytecode = True
import numpy as np
from fractions import Fraction as F
from collections import Counter
_src = open("<local-path>").read().split("# ---- item 5a")[0]
exec(_src)                                   # exec'd unedited: Wh, P[0..60], ad, ADm, roots, idx, V, Vinv, kk, karr, cb, a, mult, CM ...
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}
def rep(k, v): OUT[k] = v; print(k, ":", json.dumps(v, default=str)[:700], flush=True)
I248 = np.eye(248, dtype=np.int64); Pf = [p.astype(float) for p in P]
# ================= ITEM 1: the half day on the 248
P15, P30 = P[15], P[30]
rep("order_P15", next(k for k in range(1, 9) if (np.linalg.matrix_power(P15, k) == I248).all()))
eigs = {}
for lam_k in range(4):   # eigenvalue i^lam_k
    eigs[lam_k] = int(round(sum(np.trace(np.linalg.matrix_power(P15, t)) * np.exp(-2j * np.pi * lam_k * t / 4) for t in range(4)).real / 4))
rep("P15_eigenvalue_multiplicities_(+1,+i,-1,-i)", [eigs[0], eigs[1], eigs[2], eigs[3]])
# cross-check from run 1837 table: k/60 -> i^k
mk = {k: mult[k] for k in range(60)}
rep("same_from_k_table", [sum(mk[k] for k in range(60) if k % 4 == r) for r in range(4)])
rep("P15_squared_equals_P30", bool((P15 @ P15 == P30).all()))
d30 = np.diag(P30); rep("P30_is_diagonal", bool((P30 == np.diag(d30)).all()))
odd = np.where(d30 == -1)[0]; even = np.where(d30 == 1)[0]
rep("dim_V_odd_dim_even", [len(odd), len(even)]); rep("odd_all_roots", bool(odd.max() < 240))
Jt = P15[np.ix_(odd, odd)].astype(float)
rep("Jtick_square_plus_1_residual", float(np.abs(Jt @ Jt + np.eye(len(odd))).max()))
Pe = P15[np.ix_(even, even)]
rep("even_part_involution", bool((Pe @ Pe == np.eye(len(even), dtype=np.int64)).all()))
rep("even_part_plus1_minus1_dims", [int((len(even) + np.trace(Pe)) // 2), int((len(even) - np.trace(Pe)) // 2)])
# gamma: the root with W^15 gamma = -gamma
perm15 = np.array([idx[tuple(int(x) for x in (np.linalg.matrix_power(W, 15) @ R[i]))] for i in range(240)])
neg = np.array([idx[tuple(-int(x) for x in R[i])] for i in range(240)])
gam_list = [i for i in range(240) if perm15[i] == neg[i]]
rep("roots_with_W15_alpha_eq_minus_alpha", [roots[i] for i in gam_list])
g_i = gam_list[0]; gv = R[g_i]
sg = np.eye(8, dtype=np.int64) - np.outer(gv, gv @ CM)    # s_gamma on simple-root coordinates
rep("W15_equals_s_gamma_on_h_and_roots", bool((np.linalg.matrix_power(W, 15) == sg).all()))
Rg = np.array([[int(R[i] @ CM @ gv)] for i in range(240)])[:, 0]
rep("<alpha,gamma>_histogram", dict(sorted(Counter(Rg.tolist()).items())))
rep("V_odd_equals_roots_with_<alpha,gamma>=+-1", bool(set(odd.tolist()) == set(np.where(np.abs(Rg) == 1)[0].tolist())))
eg, fg = ad[g_i], ad[neg[g_i]]
Hg = ADm(np.concatenate([np.zeros(240), gv.astype(float)]))      # ad of gamma-check (simply laced: same coordinates)
c_ef = eg @ fg - fg @ eg
sgn = 1.0 if np.abs(c_ef - Hg).max() < 1e-9 else (-1.0 if np.abs(c_ef + Hg).max() < 1e-9 else 0)
rep("[e,f]_equals_(+1,-1)_times_ad_gamma_check", sgn)
if sgn == -1.0: fg = -fg
rep("sl2_residuals_[h,e]-2e,[h,f]+2f", [float(np.abs(Hg @ eg - eg @ Hg - 2 * eg).max()), float(np.abs(Hg @ fg - fg @ Hg + 2 * fg).max())])
ng = expm_nil(eg) @ expm_nil(-fg) @ expm_nil(eg); ngr = np.rint(ng); rep("n_gamma_integer_resid", float(np.abs(ng - ngr).max())); ngi = ngr.astype(np.int64)
rep("n_gamma_order", next(k for k in range(1, 17) if (np.linalg.matrix_power(ngi, k) == I248).all()))
rep("n_gamma_acts_as_s_gamma_on_h", bool((ngi[240:, 240:] == sg).all()))
Tm = P15 @ np.rint(np.linalg.inv(ngr)).astype(np.int64)
rep("T=P15*n_gamma^-1_is_diagonal", bool((Tm == np.diag(np.diag(Tm))).all()))
td = np.diag(Tm); rep("T_on_h_is_identity", bool((td[240:] == 1).all()))
rep("T_values_on_roots_(+1,-1)_counts", [int((td[:240] == 1).sum()), int((td[:240] == -1).sum())])
rep("T_on_V_odd_(+1,-1)", [int((td[odd] == 1).sum()), int((td[odd] == -1).sum())])
rep("T_on_roots_pm_gamma", [int(td[g_i]), int(td[neg[g_i]])])
E7r = np.where(Rg == 0)[0]; rep("T_on_E7_roots_(+1,-1)", [int((td[E7r] == 1).sum()), int((td[E7r] == -1).sum())])
sim = [idx[tuple(int(x) for x in e8.node(i))] for i in range(8)]; s_vec = np.array([td[j] for j in sim])
rep("T_as_sign_character_on_simple_roots", s_vec.tolist())
chk = all(td[i] == int(np.prod([s_vec[j] ** (int(R[i][j]) % 2) for j in range(8)])) for i in range(240)); rep("T_is_multiplicative_character", bool(chk))
rep("[P15,n_gamma]_commutator_norm", int(np.abs(P15 @ ngi - ngi @ P15).max()))
# is n_gamma on V_odd the matrix X1 = e - f ?
X1 = (eg - fg)[np.ix_(odd, odd)]; X2 = (eg + fg)[np.ix_(odd, odd)]; X3 = Hg[np.ix_(odd, odd)]
rep("ad(sl2)_leaves_V_odd_invariant_resid", float(max(np.abs((eg)[np.ix_(even, odd)]).max(), np.abs(eg[np.ix_(odd, even)]).max(), np.abs(Hg[np.ix_(even, odd)]).max())))
rep("n_gamma_on_V_odd_minus_(e-f)_resid", float(np.abs(ngi[np.ix_(odd, odd)] - X1).max()))
# ================= ITEM 2: the units on V_odd
n_ = len(odd); Id = np.eye(n_)
rep("X1^2+1,X2^2-1,X3^2-1_residuals", [float(np.abs(X1 @ X1 + Id).max()), float(np.abs(X2 @ X2 - Id).max()), float(np.abs(X3 @ X3 - Id).max())])
rep("anticommutators_X1X2,X1X3,X2X3", [float(np.abs(X1 @ X2 + X2 @ X1).max()), float(np.abs(X1 @ X3 + X3 @ X1).max()), float(np.abs(X2 @ X3 + X3 @ X2).max())])
rep("X1X2_vs_+-X3", [float(np.abs(X1 @ X2 - X3).max()), float(np.abs(X1 @ X2 + X3).max())])
# real structure: commutant of E7 -- E7 = roots with <alpha,gamma>=0 plus h perp gamma
e7_cols = list(E7r) + [240 + j for j in range(8)]
Ee7 = [np.eye(248)[:, j] for j in E7r]
hperp = [np.eye(248)[:, 240 + j] for j in range(8)]
# h perp gamma: coefficients c in coroot coords with <c, gamma>=0 ; basis of null space of (gv @ CM)
_, _, vh = np.linalg.svd((gv @ CM).reshape(1, 8).astype(float)); hp_basis = vh[1:].T
E7b = [np.eye(248)[:, j] for j in E7r] + [np.concatenate([np.zeros(240), hp_basis[:, j]]) for j in range(7)]
rep("dim_E7_(roots+h_perp)", len(E7b))
ADodd = [ADm(x)[np.ix_(odd, odd)] for x in E7b]
M = np.array([(a_ @ Jt - Jt @ a_).ravel() for a_ in ADodd]).T
sv = np.linalg.svd(M, compute_uv=False); rep("dim_of_E7_commuting_with_Jtick_on_V_odd", int((sv < 1e-9).sum()))
M0 = np.array([(a_ @ X1 - X1 @ a_).ravel() for a_ in ADodd]).T
rep("max_[ad E7, X1]_on_V_odd", float(np.abs(M0).max()))
# fixed subalgebra of P15 inside E7: x with P15 x = x
Ffix = np.array([(P15.astype(float) @ x - x) for x in E7b]).T
rep("dim_of_E7_fixed_by_Ad(P15)", int((np.linalg.svd(Ffix, compute_uv=False) < 1e-9).sum()))
# J_tick against the sl2 span
Xs = [X1, X2, X3]; Gm_ = np.array([[np.trace(p.T @ q) for q in Xs] for p in Xs]); bvec_ = np.array([np.trace(p.T @ Jt) for p in Xs])
cs = np.linalg.solve(Gm_, bvec_); resid = Jt - sum(c * X for c, X in zip(cs, Xs))
rep("Jtick_coords_on_(X1,X2,X3)", cs.tolist()); rep("Jtick_off_sl2_residual", float(np.abs(resid).max()))
# lifts along the real torus exp(s H_gamma): J_s = e^{sH} P15 on V_odd
from scipy.linalg import expm as sexpm
fam = []
for s in (0.0, 0.3, 0.7, 1.0):
    Ts = sexpm(s * Hg); Js = (Ts @ P15.astype(float))[np.ix_(odd, odd)]
    c_ = np.linalg.solve(Gm_, np.array([np.trace(p.T @ Js) for p in Xs]))
    # lift squared unchanged? (T_s Wh)^2 vs Wh^2
    M2 = (Ts @ Whf) @ (Ts @ Whf)
    fam.append({"s": s, "J2+1_resid": float(np.abs(Js @ Js + Id).max()), "coords_X1X2X3": c_.tolist(), "cosh_s": float(np.cosh(s)), "sinh_s": float(np.sinh(s)),
                "(TW)^2_minus_W^2": float(np.abs(M2 - Pf[2]).max()), "off_sl2": float(np.abs(Js - sum(c * X for c, X in zip(c_, Xs))).max())})
rep("family_lifts_T_s=exp(s*ad gamma-check)", fam)
# finite sign lifts: all 256 sign characters on simple roots
nco = np.array([[int(R[i][j]) for j in range(8)] for i in range(240)])
cnt = Counter(); examples = []
for bits in range(256):
    sv_ = np.array([-1 if (bits >> j) & 1 else 1 for j in range(8)])
    tdg = np.concatenate([np.array([int(np.prod([sv_[j] ** (nco[i][j] % 2) for j in range(8)])) for i in range(240)]), np.ones(8, dtype=np.int64)])
    Mi = (np.diag(tdg) @ Wh).astype(np.int64)
    pw = [I248]
    for _ in range(120): pw.append(Mi @ pw[-1])
    order = next((k for k in range(1, 121) if (pw[k] == I248).all()), None)
    a30 = pw[30]; odd_sign = None
    if (a30 == np.diag(np.diag(a30))).all():
        dd = np.diag(a30)[odd]; odd_sign = (int(dd.min()), int(dd.max()))
    Jm = pw[15][np.ix_(odd, odd)].astype(float)
    sq = float(np.abs(Jm @ Jm + Id).max()) < 1e-9
    c_ = np.linalg.solve(Gm_, np.array([np.trace(p.T @ Jm) for p in Xs])); off = float(np.abs(Jm - sum(c * X for c, X in zip(c_, Xs))).max())
    key = (order, odd_sign, sq, off < 1e-9, tuple(np.round(c_, 3)) if off < 1e-9 else None, bool(np.abs(Jm - Jt).max() < 1e-9), bool(np.abs(Jm + Jt).max() < 1e-9))
    cnt[key] += 1
rep("256_sign_lifts_(order,odd_sign_of_M^30,J^2=-1,in_sl2,coords,=Jtick,=-Jtick)_count", {str(k): v for k, v in sorted(cnt.items(), key=str)})
# ================= ITEM 3: canonical J of the tick on the 248
from scipy.linalg import cholesky
Lc = cholesky(CM.astype(float), lower=False)            # CM = Lc^T Lc
Bm = np.zeros((248, 248)); Bm[:240, :240] = np.eye(240); Bm[240:, 240:] = Lc; Bi = np.linalg.inv(Bm)
Wo = Bm @ Whf @ Bi; rep("Wo_orthogonal_residual", float(np.abs(Wo @ Wo.T - np.eye(248)).max()))
def quarter_turn(V, tol=1e-6):      # verbatim from sims/run1793/partA1.py (the CRY-860 function)
    A = (V - V.T) / 2; w, U = np.linalg.eigh(-A @ A); s = np.sqrt(np.clip(w, 0, None)); keep = s > tol
    Pinv = (U[:, keep] * (1 / s[keep])) @ U[:, keep].T; Pp = U[:, keep] @ U[:, keep].T
    return A @ Pinv, Pp, int((~keep).sum())
Jc, Pc, k0 = quarter_turn(Wo)
rep("singular_dims_of_A_(+-1_eigenspaces)", k0)
rep("Jcan^2+Pi_residual", float(np.abs(Jc @ Jc + Pc).max())); rep("Jcan_commutes_with_Wo", float(np.abs(Jc @ Wo - Wo @ Jc).max()))
rep("Jcan_antisymmetric_residual", float(np.abs(Jc + Jc.T).max()))
# eigen construction in std coordinates
Jc_std = Bi @ Jc @ Bm
Pk = lambda k: sum(np.exp(-2j * np.pi * k * t / 60) * Pf[t] for t in range(60)) / 60
Jeig = sum(1j * Pk(k) for k in range(1, 30)) - sum(1j * Pk(k) for k in range(31, 60))
rep("Jcan_formula_vs_eigen_sign_construction_residual", float(np.abs(Jeig - Jc_std).max()))
rep("Jcan_is_integer_matrix?_max_dist_to_int", float(np.abs(Jc_std - np.rint(Jc_std)).max()))
rep("Jcan_distinct_nonzero_entries_(abs,3 digits)_count", len(set(np.round(np.abs(Jc_std[np.abs(Jc_std) > 1e-9]), 6).tolist())))
Pc_std = Bi @ Pc @ Bm
rep("Jcan_preserves_V_odd", float(np.abs(Jc_std[np.ix_(even, odd)]).max()))
Jo = Jc_std[np.ix_(odd, odd)]
rep("odd:|Jcan-Jtick|,|Jcan+Jtick|", [float(np.abs(Jo - Jt).max()), float(np.abs(Jo + Jt).max())])
Pag = (np.eye(n_) - Jo @ Jt) / 2; rep("odd:dim_where_Jcan=Jtick_(trace of (1-JcJt)/2)", float(np.trace(Pag)))
rep("odd:projector_idempotent_resid", float(np.abs(Pag @ Pag - Pag).max()))
tab = {}
for k in range(1, 60):
    if k % 2 == 1 and mk[k]:
        jt = [1, 1j, -1, -1j][k % 4] / 1; jc = 1j * (1 if k < 30 else -1)
        tab[k] = {"mult": mk[k], "i^k": str(jt), "Jcan": str(jc), "agree": bool(abs(jt - jc) < 1e-9)}
rep("odd_k_table", tab)
rep("odd_agree_dim_from_table", sum(v["mult"] for v in tab.values() if v["agree"])); rep("odd_total", sum(v["mult"] for v in tab.values()))
# no power of the tick squares to -1 on the even part: m*k = 15 mod 30 impossible for k even
rep("powers_of_tick_with_square_-1_on_even_states", [m for m in range(1, 61) if all((m * k) % 30 == 15 for k in range(0, 60, 2) if mk[k])])
rep("orders_of_eigenvalues_on_odd_states", sorted(Counter(60 // np.gcd(k, 60) for k in range(60) if k % 2 == 1 for _ in range(mk[k])).items()))
rep("orders_of_eigenvalues_on_even_states", sorted(Counter(60 // np.gcd(k, 60) for k in range(60) if k % 2 == 0 for _ in range(mk[k])).items()))
rep("real_eigenvalue_multiplicities_+1,-1", [mk[0], mk[30]])
cdim = mk[0] ** 2 + mk[30] ** 2 + sum(2 * mk[k] ** 2 for k in range(1, 30)); rep("real_commutant_dim_of_tick", cdim)
rep("central_complex_structures:_pairs_k,60-k_blocks_count", sum(1 for k in range(1, 30) if mk[k]))
# J exists on all 248 commuting with tick: choose any complex structure on the real eigenspaces
rep("all_real_eigenvalue_mults_even", bool(mk[0] % 2 == 0 and mk[30] % 2 == 0))
# ================= ITEM 4: CRY-692 and the walk
sys.path.insert(0, "<local-path>")
import importlib.util
try:
    from lib03 import V_b, Lq, Rq
    qs = np.array([[0.31, 0.57, 0.83], [0.2, 0.9, 1.1], [1.3, 0.4, 0.7], [0.0, 0.0, 0.0], [np.pi / 2, 0.3, 0.2]])
    wk = []
    for G, nm in ((Lq, "L"), (Rq, "R")):
        for q in qs:
            Vq = V_b(q.reshape(1, 3), G)[0]
            Jw, Pw_, k0w = quarter_turn(Vq)
            ev = np.linalg.eigvals(Vq)
            real_ev = sorted(np.round(ev[np.abs(ev.imag) < 1e-9].real, 6).tolist())
            # eigen-sign construction
            w_, U_ = np.linalg.eig(Vq); Jee = (U_ @ np.diag(1j * np.sign(np.angle(w_)) * (np.abs(np.sin(np.angle(w_))) > 1e-6)) @ np.linalg.inv(U_)).real
            wk.append({"hand": nm, "q": q.tolist(), "orth_resid": float(np.abs(Vq @ Vq.T - np.eye(8)).max()), "real": float(np.abs(Vq.imag).max()) if np.iscomplexobj(Vq) else 0.0,
                       "real_eigenvalues": real_ev, "dim_ker_A": k0w, "J2+P": float(np.abs(Jw @ Jw + Pw_).max()), "[J,V]": float(np.abs(Jw @ Vq - Vq @ Jw).max()), "J_vs_eigen_sign": float(np.abs(Jw - Jee).max())})
    rep("walk_V*(q)_J_at_momenta", wk)
except Exception as ex:
    rep("walk_error", repr(ex))
# ================= ITEM 5: second labels
kar = np.array(karr)
cnt5 = {"k=0": int((kar == 0).sum()), "0<k<30": int(((kar > 0) & (kar < 30)).sum()), "k=30": int((kar == 30).sum()), "30<k<60": int((kar > 30).sum())}
rep("second_roots_by_k", cnt5)
# against the positive system of the second E8 (cb: coordinates of the 240 second roots in the second simple roots)
posm = np.array([(cb[r] >= 0).all() and cb[r].any() for r in range(240)])
rep("n_positive_roots_second_system", int(posm.sum()))
bx = [sum(F(int(cb[r][i])) * a[i] for i in range(8)) for r in range(240)]     # beta(x), x the alcove point of the tick (Kac), a = simple-root values
rep("x_alcove_values_a", [str(v) for v in a])
rep("beta(x)_of_positive_roots_in_[0,1]", bool(all((0 <= bx[r] <= 1) for r in range(240) if posm[r])))
rep("positive_roots_by_k:_k=0", int((posm & (kar == 0)).sum()))
rep("positive_roots_0<k<30", int((posm & (kar > 0) & (kar < 30)).sum())); rep("positive_roots_k=30", int((posm & (kar == 30)).sum())); rep("positive_roots_30<k<60", int((posm & (kar > 30)).sum()))
rep("roots_in_(0,30)_that_are_negative_roots", int((~posm & (kar > 0) & (kar < 30)).sum()))
rep("{0<k<30}_closed_under_addition_when_sum_is_a_root(no_wrap)", None)
# closed under addition? beta1+beta2 root with k1,k2 in (0,30), k1+k2 in (0,30) or in (30,60)?
gi = np.array(Gi); sel = [r for r in range(240) if 0 < kar[r] < 30]; viol = 0; tot = 0
cbmap = {tuple(cb[r]): r for r in range(240)}
for r1 in sel:
    for r2 in sel:
        if r1 < r2 and gi[r1, r2] == -1:        # <b1,b2> = -1 means b1+b2 is a root
            s_ = cbmap[tuple(cb[r1] + cb[r2])]; tot += 1
            if not (0 < kar[s_] < 30): viol += 1
rep("pairs_in_(0,30)_with_root_sum:_total,_sum_leaves_(0,30)", [tot, viol])
# the half day on the second side: P15 = V diag(i^k) V^-1
Dh = np.diag(np.exp(2j * np.pi * 15 * kk / 60)); rep("P15_equals_V_diag(i^k)_Vinv_resid", float(np.abs(V @ Dh @ Vinv - Pf[15]).max()))
rep("P30_equals_V_diag((-1)^k)_Vinv_resid", float(np.abs(V @ np.diag(np.exp(2j * np.pi * 30 * kk / 60)) @ Vinv - Pf[30]).max()))
# V_odd on the second side: second roots with k odd
rep("second_roots_with_k_odd", int((kar % 2 == 1).sum()))
json.dump(OUT, open(os.path.join(HERE, "results.json"), "w"), indent=1, default=str)
print("done")
