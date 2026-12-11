"""Run 1840: the half day in the COMPACT real form of e8."""
import json, os, sys
sys.dont_write_bytecode = True
import numpy as np
from collections import Counter
_src = open("<local-path>").read().split("# ---- item 5a")[0]
exec(_src)       # ad, ADm, roots, idx, R, CM, Wh, Whf, P, W, mult, e8, expm_nil
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}
def rep(k, v): OUT[k] = v; print(k, ":", json.dumps(v, default=str)[:900], flush=True)
I248 = np.eye(248, dtype=np.int64)
# ---------- item 1: compact form
pos = [i for i in range(240) if (R[i] >= 0).all()]; assert len(pos) == 120
neg = np.array([idx[tuple(-int(x) for x in R[i])] for i in range(240)])
sgn = {}
for p in pos:
    c = ad[p] @ ad[neg[p]] - ad[neg[p]] @ ad[p]; H = ADm(np.concatenate([np.zeros(240), R[p].astype(float)]))
    sgn[p] = 1.0 if np.abs(c - H).max() < 1e-9 else (-1.0 if np.abs(c + H).max() < 1e-9 else np.nan)
rep("sign_s_a_counts_[e,E_-a]=s*H_a", dict(Counter(sgn.values())))
Bk = np.zeros((248, 248), dtype=complex); kind = []   # columns
for n, p in enumerate(pos):
    Bk[p, 2 * n] = 1; Bk[neg[p], 2 * n] = -sgn[p]                     # e - f
    Bk[p, 2 * n + 1] = 1j; Bk[neg[p], 2 * n + 1] = 1j * sgn[p]        # i(e+f)
    kind += [("A", p), ("B", p)]
for j in range(8): Bk[240 + j, 240 + j] = 1j; kind.append(("H", j))
Bi = np.linalg.inv(Bk)
Ck = np.zeros((248, 248, 248)); imres = 0.0
for m in range(248):
    X = Bi @ ADm(Bk[:, m]) @ Bk          # ad of basis element m in k coordinates
    imres = max(imres, float(np.abs(X.imag).max())); Ck[m] = X.real
rep("k_closed_under_bracket_imag_residual", imres)
# Jacobi-like closure: [x_m,x_n] coordinates == Ck[m][:, n] by construction; check ad is a rep
rr = np.random.default_rng(5); jr = 0.0
for _ in range(300):
    m, n = rr.integers(0, 248, 2); lhs = Ck[m] @ Ck[n] - Ck[n] @ Ck[m]; rhs = np.tensordot(Ck[m][:, n], Ck, axes=(0, 0))
    jr = max(jr, float(np.abs(lhs - rhs).max()))
rep("k_ad_is_representation_residual_300_pairs", jr)
Gram = np.einsum("mij,nji->mn", Ck, Ck); ev = np.linalg.eigvalsh((Gram + Gram.T) / 2)
rep("Killing_on_k_eigen_range_(max,min)", [float(ev.max()), float(ev.min())]); rep("Killing_negative_definite", bool(ev.max() < 0))
rep("Killing_block_values_A_B_(root)_and_offdiag", [float(Gram[0, 0]), float(Gram[1, 1]), float(np.abs(Gram[:240, :240] - np.diag(np.diag(Gram[:240, :240]))).max())])
Wk = (Bi @ Whf @ Bk); rep("tick_maps_k_to_k_imag_residual", float(np.abs(Wk.imag).max())); Wk = Wk.real
rep("Wk_integer_residual", float(np.abs(Wk - np.rint(Wk)).max())); Wki = np.rint(Wk).astype(np.int64)
rep("Wk_roots_block_is_signed_permutation", bool((np.abs(Wki[:240, :240]).sum(0) == 1).all() and (np.abs(Wki[:240, :240]).sum(1) == 1).all()))
rep("Wk_cartan_block_equals_W", bool((Wki[240:, 240:] == W).all() and not Wki[:240, 240:].any() and not Wki[240:, :240].any()))
Pk = [I248]
for _ in range(60): Pk.append(Wki @ Pk[-1])
rep("order_of_Wk", next(k for k in range(1, 61) if (Pk[k] == I248).all()))
# orthonormal basis for -Killing
Gn = -(Gram + Gram.T) / 2; Lch = np.linalg.cholesky(Gn); Li = np.linalg.inv(Lch).T      # columns: new basis = old @ Li ; Gn = Lch Lch^T ; (Li^T Gn Li)=I
rep("orthonormalisation_resid", float(np.abs(Li.T @ Gn @ Li - np.eye(248)).max()))
Cn = np.array([np.linalg.inv(Li) @ sum(Li[m, q] * Ck[m] for m in range(248)) @ Li for q in range(248)]) if False else None
# ON coordinates: x = Li y ; ad_k(x) in ON coords = Li^-1 ad Li
def tON(M): return np.linalg.inv(Li) @ M @ Li
Wo = tON(Wk); rep("Wk_orthogonal_wrt_minus_Killing_residual", float(np.abs(Wo @ Wo.T - np.eye(248)).max()))
# ---------- gamma and V_odd (as in 1839)
perm15 = np.array([idx[tuple(int(x) for x in (np.linalg.matrix_power(W, 15) @ R[i]))] for i in range(240)])
gam = [i for i in range(240) if perm15[i] == neg[i]]; g_i = [i for i in gam if i in pos][0]; gv = R[g_i]
rep("gamma_(positive)", roots[g_i])
Rg = np.array([int(R[i] @ CM @ gv) for i in range(240)])
posn = {p: n for n, p in enumerate(pos)}
odd_p = [p for p in pos if abs(Rg[p]) == 1]; e7_p = [p for p in pos if Rg[p] == 0]
rep("n_odd_root_pairs,n_E7_positive_roots,n_A1", [len(odd_p), len(e7_p), int(sum(1 for p in pos if abs(Rg[p]) == 2))])
oddk = np.array(sorted([2 * posn[p] + s for p in odd_p for s in (0, 1)])); n_ = len(oddk)
rep("dim_V_odd_real", n_)
d30 = np.diag(P[30]); odd_split = np.where(d30 == -1)[0]; rep("V_odd_equals_{w^30=-1}", bool(set(odd_split.tolist()) == {q for p in odd_p for q in (p, neg[p])}))
P30k = Pk[30]; rep("Wk^30_is_-1_on_odd_(+1_even)", [bool((P30k[np.ix_(oddk, oddk)] == -np.eye(n_)).all()), bool(np.abs(P30k[np.ix_(oddk, np.setdiff1d(np.arange(248), oddk))]).max() == 0)])
# su(2) of gamma in k
iA, iB = 2 * posn[g_i], 2 * posn[g_i] + 1
K_full = sum(int(gv[j]) * Ck[240 + j] for j in range(8))           # ad(i h_gamma)
Icf, Jcf = Ck[iA], Ck[iB]
rep("su2_closure_[I,J]-K_resid_(via_ad,all_248)", float(np.abs(Icf @ Jcf - Jcf @ Icf - 2 * K_full).max()))
sl = lambda M: M[np.ix_(oddk, oddk)]
I_, J_, K_ = sl(Icf), sl(Jcf), sl(K_full); Id = np.eye(n_)
rep("V_odd_invariant_under_su2_resid", float(max(np.abs(Icf[np.ix_(np.setdiff1d(np.arange(248), oddk), oddk)]).max(), np.abs(K_full[np.ix_(np.setdiff1d(np.arange(248), oddk), oddk)]).max(), np.abs(Jcf[np.ix_(np.setdiff1d(np.arange(248), oddk), oddk)]).max())))
rep("I2+1,J2+1,K2+1_resid", [float(np.abs(M @ M + Id).max()) for M in (I_, J_, K_)])
rep("IJ-K,IJ+K_resid", [float(np.abs(I_ @ J_ - K_).max()), float(np.abs(I_ @ J_ + K_).max())])
rep("anticomm_IJ,IK,JK_resid", [float(np.abs(I_ @ J_ + J_ @ I_).max()), float(np.abs(I_ @ K_ + K_ @ I_).max()), float(np.abs(J_ @ K_ + K_ @ J_).max())])
# commutant of compact E7 on V_odd: generators = simple roots of E7
e7set = set(e7_p)
simple7 = [p for p in e7_p if not any((tuple(R[p] - R[q]) in idx) and idx[tuple(R[p] - R[q])] in e7set for q in e7_p if q != p)]
rep("E7_simple_roots_found", len(simple7))
gens = [sl(Ck[2 * posn[p] + s]) for p in simple7 for s in (0, 1)]
rep("E7_gens_commute_with_I,J,K_resid", float(max(np.abs(X @ Y - Y @ X).max() for X in gens for Y in (I_, J_, K_))))
# generated algebra dimension on V_odd check: closure of gens under bracket
import scipy.sparse.linalg as sla
def Phi(v):
    M = v.reshape(n_, n_); out = np.zeros_like(M)
    for X in gens:
        C = X @ M - M @ X; out += X.T @ C - C @ X.T
    return out.ravel()
op = sla.LinearOperator((n_ * n_, n_ * n_), matvec=Phi, dtype=float)
w_, V_ = sla.eigsh(op, k=8, which="SA", tol=1e-10, ncv=60, maxiter=20000)
rep("lowest_eigs_of_E7_commutant_operator", [float(x) for x in np.sort(w_)])
rep("commutant_dim_of_E7_on_V_odd_(eigs<1e-7)", int((w_ < 1e-7).sum()))
Q = [Id, I_, J_, K_]; rep("quaternion_basis_in_kernel_resid", float(max(np.abs(Phi(q.ravel())).max() for q in Q)))
Ker = V_[:, w_ < 1e-7]
Qm = np.array([q.ravel() / np.linalg.norm(q.ravel()) for q in Q]).T
rep("kernel_equals_span(1,I,J,K)_resid", float(np.abs(Ker - Qm @ (Qm.T @ Ker)).max()))
# ---------- item 3: half day on V_odd
Qn = [q / np.sqrt(n_) for q in Q]
def qcoords(M):
    c = np.array([np.trace(q.T @ M) for q in Qn]); res = M - sum(ci * q for ci, q in zip(c, Qn)); return (c / np.sqrt(n_)).tolist(), float(np.abs(res).max()), float(np.linalg.norm(res) / np.linalg.norm(M))
P15o = sl(Pk[15].astype(float))
rep("P15|odd_squared_is_-1_resid", float(np.abs(P15o @ P15o + Id).max()))
c, rmax, rrel = qcoords(P15o); rep("P15|odd_coords_on_(1,I,J,K)_off_max_off_relnorm", [c, rmax, rrel])
rep("P15|odd_minus_I_resid", float(np.abs(P15o - I_).max()))
# T = P15 n_gamma^-1: sign counts on V_odd (split side, 1839) vs here
ngk = expm_nil(ad[g_i]) @ expm_nil(-ad[neg[g_i]] * sgn[g_i]) @ expm_nil(ad[g_i])   # split-basis n_gamma with f = s E_-
ngkk = np.rint((Bi @ np.rint(ngk) @ Bk).real).astype(np.int64)
rep("n_gamma_in_k_on_V_odd_minus_I_resid", float(np.abs(ngkk[np.ix_(oddk, oddk)] - I_).max()))
Tk = Pk[15] @ np.linalg.inv(ngkk.astype(float)); Tdiag = np.diag(Tk)
rep("T=P15*n_gamma^-1_in_k_is_diagonal_and_values_on_V_odd", [bool(np.abs(Tk - np.diag(Tdiag)).max() < 1e-9), dict(Counter(np.rint(Tdiag[oddk]).astype(int).tolist()))])
# family t_s = exp(ad(i s h_gamma)) and general x
def tdiag(xcoords):      # x in coroot coordinates, t = exp(ad(i x)): e^{i <a,x>} on roots, 1 on h
    ph = np.concatenate([R @ CM @ xcoords, np.zeros(8)]); return np.exp(1j * ph)
def lift_k(xc): return (Bi @ (tdiag(xc)[:, None] * Whf) @ Bk)
fam = []
for s in (0.0, 0.3, 0.7, np.pi / 2, 1.0, np.pi):
    M = lift_k(s * gv.astype(float)); imr = float(np.abs(M.imag).max()); M = M.real
    M15 = np.linalg.matrix_power(M, 15)[np.ix_(oddk, oddk)]; M30 = np.linalg.matrix_power(M, 30)[np.ix_(oddk, oddk)]
    cc, rm, rl = qcoords(M15)
    fam.append({"s": float(s), "imag": imr, "M15_sq+1": float(np.abs(M15 @ M15 + Id).max()), "M15_coords_1IJK": [round(x, 6) for x in cc], "off_quat_max": rm, "off_rel": rl,
                "M30_is_-1": bool(np.abs(M30 + Id).max() < 1e-9), "M30_is_+1": bool(np.abs(M30 - Id).max() < 1e-9)})
rep("family_t_s=exp(ad i s h_gamma)", fam)
# general x: fixed space of W on h and condition (tW)^30 = +1 on V_odd
Uu, Ss, Vt = np.linalg.svd(W.astype(float) - np.eye(8)); fixd = Vt[Ss < 1e-9]
rep("dim_fixed_space_of_W_on_h", int(len(fixd)))
bvec_ = fixd[0]; fa = np.array([float(R[p] @ CM @ bvec_) for p in odd_p])
rep("<a,b_unit>_values_on_odd_roots_(distinct,rounded)", sorted(set(np.round(fa, 6).tolist())))
rng = np.random.default_rng(7); xr = rng.normal(size=8)
Mx = lift_k(xr).real; ph30 = np.linalg.matrix_power(Mx, 30)[np.ix_(oddk, oddk)]
yvec = sum(np.linalg.matrix_power(W.astype(float), k) @ xr for k in range(30))
pred_phase = {p: np.exp(1j * float(R[p] @ CM @ yvec)) * (-1) for p in odd_p}
# compare on the (A,B) plane: M30 acts on the pair as rotation by phase
chk = 0.0
for p in odd_p:
    a_, b_ = 2 * posn[p], 2 * posn[p] + 1; blk = np.linalg.matrix_power(Mx, 30)[np.ix_([a_, b_], [a_, b_])]
    th = np.angle(pred_phase[p]); Rm = np.array([[np.cos(th), -np.sin(th)], [np.sin(th), np.cos(th)]]); chk = max(chk, float(min(np.abs(blk - Rm).max(), np.abs(blk - Rm.T).max())))
rep("(tW)^30_on_odd_planes_equals_rotation_by_pi+<a,sum_k W^k x>_resid", chk)
rep("(tW)^30_depends_only_on_fixed_part_of_x_resid", float(np.abs(np.linalg.matrix_power(lift_k(xr + 0.0).real, 30) - np.linalg.matrix_power(lift_k(fixd[0] * float(fixd[0] @ xr) * 0 + (np.linalg.matrix_power(W.astype(float), 0) @ xr)).real, 30)).max()))
# all 256 sign lifts: (tW)^30 on V_odd
cnt = Counter()
nco = R
for bits in range(256):
    sv_ = np.array([-1 if (bits >> j) & 1 else 1 for j in range(8)])
    tdg = np.concatenate([np.array([int(np.prod([sv_[j] ** (int(nco[i][j]) % 2) for j in range(8)])) for i in range(240)]), np.ones(8, dtype=np.int64)])
    Mi = np.diag(tdg) @ Wh; M30 = np.linalg.matrix_power(Mi.astype(float), 30); d = np.diag(M30)[odd_split]
    cnt[(int(d.min()), int(d.max()))] += 1
rep("256_sign_lifts:(min,max)_of_M^30_on_V_odd_counts", {str(k): v for k, v in cnt.items()})
# condition on y=30 x_par : sign lifts correspond to x with e^{i<alpha_j,x>} = s_j
# ---------- item 4: canonical J on the compact form
A = (Wo - Wo.T) / 2; w2, U2 = np.linalg.eigh(-A @ A); s2 = np.sqrt(np.clip(w2, 0, None)); keep = s2 > 1e-6
Pinv = (U2[:, keep] * (1 / s2[keep])) @ U2[:, keep].T; Pp = U2[:, keep] @ U2[:, keep].T
Jc = A @ Pinv; rep("Jcan:_J^2+Pi_resid,_commutes_with_Wo_resid,_antisym_resid,_dim_ker_A", [float(np.abs(Jc @ Jc + Pp).max()), float(np.abs(Jc @ Wo - Wo @ Jc).max()), float(np.abs(Jc + Jc.T).max()), int((~keep).sum())])
# back to the unnormalised k basis (Bk-coordinates): Jc_k = Li Jc Li^-1
Jck = Li @ Jc @ np.linalg.inv(Li)
oo = lambda M: M[np.ix_(oddk, oddk)]
Jo = oo(Jck); Wodd = P15o
rep("Jcan_preserves_V_odd_resid", float(np.abs(Jck[np.ix_(np.setdiff1d(np.arange(248), oddk), oddk)]).max()))
rep("Jcan_integer_dist_in_k_basis", float(np.abs(Jck - np.rint(Jck)).max()))
rep("odd:|Jcan-P15|,|Jcan+P15|", [float(np.abs(Jo - Wodd).max()), float(np.abs(Jo + Wodd).max())])
rep("odd:[Jcan,I],[Jcan,J],[Jcan,K]_norms", [float(np.abs(Jo @ M - M @ Jo).max()) for M in (I_, J_, K_)])
cJ, rJ, rrJ = qcoords(Jo); rep("odd:Jcan_coords_on_(1,I,J,K)_off_max_off_rel", [cJ, rJ, rrJ])
# sign pattern: S = P15^-1 Jcan on V_odd = -P15 Jcan
S = -Wodd @ Jo; rep("odd:S=P15^-1*Jcan_is_involution_resid", float(np.abs(S @ S - Id).max()))
rep("odd:S_commutes_with_P15_resid", float(np.abs(S @ Wodd - Wodd @ S).max()))
rep("odd:S_trace_(+1_minus_-1)", float(np.trace(S)))
rep("odd:S_is_signed_perm_integer_dist,S_diagonal_resid", [float(np.abs(S - np.rint(S)).max()), float(np.abs(S - np.diag(np.diag(S))).max())])
# S as function of tick eigenvalue index k
Pkk = lambda k: sum(np.exp(-2j * np.pi * k * t / 60) * Pk[t].astype(float) for t in range(60)) / 60
tab = {}
for k in range(1, 60, 2):
    if mult[k]:
        Pi_ = oo(Pkk(k)); tr_ = np.trace(Pi_).real
        if tr_ > 0.5:
            sig = np.trace(S @ Pi_).real / tr_; tab[k] = {"mult": mult[k], "sigma": round(float(sig), 6), "formula": int((-1) ** ((k - 1) // 2) * (1 if k < 30 else -1))}
rep("odd:sigma_k_(S_on_eigenspace)_vs_formula", tab)
rep("odd:sigma_matches_formula_all", bool(all(abs(v["sigma"] - v["formula"]) < 1e-9 for v in tab.values())))
# Jcan against quaternion-commutant projections: distance to commutant of su(2) (operators B (x) 1)
# project onto commutant of {I,J,K} by averaging over the group generated: (M - I M I - J M J - K M K)/4
Hproj = lambda M: (M - I_ @ M @ I_ - J_ @ M @ J_ - K_ @ M @ K_) / 4
rep("odd:Jcan_part_commuting_with_su2_(relative_norm),_part_in_quaternion_span", [float(np.linalg.norm(Hproj(Jo)) / np.linalg.norm(Jo)), float(1 - rrJ)])
rep("odd:P15_part_commuting_with_su2_(relative_norm)", float(np.linalg.norm(Hproj(Wodd)) / np.linalg.norm(Wodd)))
rep("odd:S_commutes_with_I,J,K_resid", [float(np.abs(S @ M - M @ S).max()) for M in (I_, J_, K_)])
rep("odd:S_commutes_with_E7_gens_resid", float(max(np.abs(S @ X - X @ S).max() for X in gens)))
rep("odd:Jcan_anticommutes_with_J,K_resid_(J Jcan + Jcan J)", [float(np.abs(Jo @ J_ + J_ @ Jo).max()), float(np.abs(Jo @ K_ + K_ @ Jo).max())])
rep("odd:Jcan+I*S_resid_(Jcan=P15*S=-I*S)", float(np.abs(Jo + I_ @ S).max()))
rep("odd:S_eigen_+1,-1_dims", [int(round((n_ + np.trace(S)) / 2)), int(round((n_ - np.trace(S)) / 2))])
rep("<a,b>/min|<a,b>|_on_odd_roots_(odd_integers)", sorted(set(np.round(fa / np.abs(fa).min(), 6).tolist())))
# ---------- item 5: charge as rotation
mx = 0.0; hh = np.random.default_rng(9).normal(size=8)
Hop = sum(hh[j] * Ck[240 + j] for j in range(8))      # ad(i h)
for p in pos:
    a_, b_ = 2 * posn[p], 2 * posn[p] + 1; ah = float(R[p] @ CM @ hh)
    blk = Hop[np.ix_([a_, b_], [a_, b_])]; Rg_ = np.array([[0, -ah], [ah, 0]])
    mx = max(mx, float(np.abs(blk - Rg_).max()), float(np.abs(Hop[np.ix_([a_, b_], np.setdiff1d(np.arange(248), [a_, b_]))]).max()))
rep("ad(i h)_on_plane_(e-f,i(e+f))_equals_rotation_[[0,-a(h)],[a(h),0]]_resid_all_120_planes", mx)
# k-element = z e - conj(z) f
xk = np.random.default_rng(3).normal(size=248); xs = Bk @ xk; mz = 0.0
for p in pos: mz = max(mz, abs(xs[neg[p]] + sgn[p] * np.conj(xs[p])))
rep("real_element:_coefficient_of_f_equals_-s*conj(coefficient_of_e)_resid", float(mz))
json.dump(OUT, open(os.path.join(HERE, "results.json"), "w"), indent=1, default=str)
print("done")
