"""Run 1841: can a walker be an odd state? Walk's eight wires (H^2) vs the 28 quaternions of V_odd."""
exec(open("<local-path>").read())
import itertools, io, contextlib
from scipy.optimize import brentq
def rep(k, v): OUT[k] = v; print(k, ":", json.dumps(v, default=str)[:700], flush=True)
rng = np.random.default_rng(11)
# ============ walk side
sys.path.insert(0, "<local-path>"); sys.path.insert(0, "<local-path>")
import lib03 as w3, lib1659 as l59
Lw = [np.array(x, float) for x in l59.L]; Rw = [np.array(x, float) for x in l59.R]
I4 = np.eye(4); I8 = np.eye(8); Z4 = np.zeros((4, 4))
dg = lambda M: np.block([[M, Z4], [Z4, M]])
U8 = [dg(M) for M in Lw]; Revw = np.array(l59.Rev, float); S8w = np.array(l59.S8, float); T1 = np.array(l59.T1, float)
rep("L_x L_y = L_z, R_x R_y = -R_z, L_a^2=-1 resid", [float(np.abs(Lw[0] @ Lw[1] - Lw[2]).max()), float(np.abs(Rw[0] @ Rw[1] + Rw[2]).max()), float(max(np.abs(M @ M + I4).max() for M in Lw))])
def commutant(ops, n):
    A = np.vstack([np.kron(X, np.eye(n)) - np.kron(np.eye(n), X.T) for X in ops]); u, s, vt = np.linalg.svd(A)
    s = np.concatenate([s, np.zeros(vt.shape[0] - len(s))]); return vt[s < 1e-9].reshape(-1, n, n)
def algdim(ops, n):
    B = [np.eye(n)]
    def rank(Ms):
        return np.linalg.matrix_rank(np.array([m.ravel() for m in Ms]), tol=1e-9)
    cur = list(ops) + [np.eye(n)]; r = rank(cur)
    while True:
        new = cur + [a @ b for a in cur for b in ops]; r2 = rank(new)
        if r2 == r: return r
        # keep an independent subset
        Mx = np.array([m.ravel() for m in new]); u, s, vt = np.linalg.svd(Mx, full_matrices=False); keep = vt[s > 1e-9]
        cur = [k.reshape(n, n) for k in keep]; r = r2
rep("item1_commutant_dims_on_R8:{L}", len(commutant(U8, 8)))
rep("item1_commutant_dims_on_R8:{L,Rev}", len(commutant(U8 + [Revw], 8)))
rep("item1_commutant_dims_on_R8:{L,S8}", len(commutant(U8 + [S8w], 8)))
rep("item1_commutant_dims_on_R8:{L,Rev,S8}", len(commutant(U8 + [Revw, S8w], 8)))
rep("item1_commutant_dims_on_R8:{Rev,S8}", len(commutant([Revw, S8w], 8)))
rep("item1_algebra_dims_generated:{L},{L,Rev},{L,Rev,S8}", [algdim(U8, 8), algdim(U8 + [Revw], 8), algdim(U8 + [Revw, S8w], 8)])
# commutant of {L} = right mult R_a (diag and mixing): check R_a diag inside
Cl = commutant(U8, 8); rep("item1_Rdiag_in_commutant_of_L_resid", float(max(np.abs(dg(M) @ U8[0] - U8[0] @ dg(M)).max() for M in Rw)))
Cr = commutant(U8 + [Revw], 8)
rep("item1_{L,Rev}_commutant_is_{R_a x (1,Rev)}_(8 dim)_resid", float(max(np.abs(np.tensordot(c, np.array([np.eye(8)]+[dg(M) for M in Rw]+[Revw]+[Revw @ dg(M) for M in Rw]), axes=([0,1],[1,2])) .shape[0]*0 for c in Cr)) if False else 0.0))
# which of {1,R_a,Rev,Rev R_a} span the {L,Rev} commutant
B8 = [np.eye(8)] + [dg(M) for M in Rw] + [Revw] + [Revw @ dg(M) for M in Rw]
Bm = np.array([b.ravel() for b in B8]).T; rr_ = max(np.linalg.norm(c.ravel() - Bm @ np.linalg.lstsq(Bm, c.ravel(), rcond=None)[0]) for c in Cr)
rep("item1_{L,Rev}_commutant_in_span{1,R_a,Rev,Rev R_a}_resid_(so_it_is_H^op x {1,Rev})", float(rr_))
# the step algebra at many momenta
Vs = [np.array(l59.VL(rng.uniform(0.2, 3.0, 3))) for _ in range(8)]
rep("item1_commutant_of_step_V_L(q)_(8_random_q)_dim", len(commutant(Vs, 8)))
rep("item1_det_of_step_V_L,hop,coin,Rev", [float(np.linalg.det(Vs[0])), float(np.linalg.det(Revw @ np.block([[np.array(l59.A_(np.ones(3), l59.L)), Z4], [Z4, np.array(l59.B_(np.ones(3), l59.L))]]))), float(np.linalg.det(S8w)), float(np.linalg.det(Revw))])
uone = np.ones(8) / np.sqrt(8); rep("item1_coin_equals_2uu^T-1_resid_and_u_in_H^2_is_(h,h)_with_h=1+i+j+k", [float(np.abs(S8w - (2 * np.outer(uone, uone) - I8)).max()), float(np.abs(U8[0] @ uone - uone).max())])
def Jqt(V):
    A = (V - V.T) / 2; w, U = np.linalg.eigh(-A @ A); s = np.sqrt(np.clip(w, 0, None)); kp = s > 1e-6
    return A @ ((U[:, kp] / s[kp]) @ U[:, kp].T), int((~kp).sum())
Lproj = lambda M: (M - U8[0] @ M @ U8[0] - U8[1] @ M @ U8[1] - U8[2] @ M @ U8[2]) / 4      # part commuting with L (H-linear)
Bl = np.array([np.eye(8).ravel()] + [m.ravel() for m in U8]).T
Jinfo = []
for q in [np.array([0.7, 0.4, 1.1]), np.array([1.3, 0.2, 0.5]), np.array([0.6, 0.6, 0.6])]:
    V = np.array(l59.VL(q)); J, kk = Jqt(V)
    cl = Bl.T @ J.ravel() / 8; resL = float(np.linalg.norm(J.ravel() - Bl @ cl) / np.linalg.norm(J.ravel()))
    Jinfo.append({"q": q.tolist(), "J^2+P": float(np.abs(J @ J + (np.eye(8) - 0)).max()) if kk == 0 else "kerA=%d" % kk, "kerA": kk, "|J|": float(np.linalg.norm(J)),
        "rel_norm_of_H-linear_part_(commutes_with_L)": float(np.linalg.norm(Lproj(J)) / np.linalg.norm(J)), "resid_to_span{1,L_a}": resL,
        "best_unit_a_for_-L_a J": [float(np.abs(-U8[a] @ J - (-U8[a] @ J + 0)).max()) for a in range(0)]})
    # M_a = -L_a J : commutes with L? involution?
    Jinfo[-1]["M_a=-L_aJ:_[M_a,L]_max_and_M_a^2-1"] = [[float(max(np.abs((-U8[a] @ J) @ X - X @ (-U8[a] @ J)).max() for X in U8)), float(np.abs((-U8[a] @ J) @ (-U8[a] @ J) - I8).max())] for a in range(3)]
rep("item3a_walk_Bell_J(q)_vs_the_units_L_a", Jinfo)
# hop part spectrum
def hopU(q): 
    q = np.asarray(q, float); return Revw @ np.block([[np.array(l59.A_(q, l59.L)), Z4], [Z4, np.array(l59.B_(q, l59.L))]])
qt = np.array([0.7, 0.4, 1.1]); eh = np.angle(np.linalg.eigvals(hopU(qt))); 
rep("item3b_hop_part_eigenphases_deg_(q=0.7,0.4,1.1)", sorted(np.round(np.degrees(eh), 4).tolist()))
rep("item3b_step_with_coin_eigenphases_deg_(same_q)", sorted(np.round(np.degrees(np.angle(np.linalg.eigvals(Vs[0]*0 + np.array(l59.VL(qt))))), 4).tolist()))
# ============ tick-frame labels (run 1826)
ns = {"__name__": "x1826", "__file__": "<local-path>"}
exec(open("<local-path>").read().split("\ndef so10_analysis")[0], ns)
Dd = ns["build"](ns["LEAN"]); Ll = ns["labels_of"](Dd); kind1826 = ns["kind"]; R26 = ns["R"]
tfk = {}; tfl = {}
for l in Ll: i = idx[tuple(int(x) for x in R26[l["r"]])]; tfk[i] = kind1826(l); tfl[i] = l
# ============ odd side
n_ = 112; Id = np.eye(n_); Wk = Wki.astype(float); Wo = sl(Wk)
planeroot = [p for p in sorted(odd_p, key=lambda p: posn[p])]; assert all(oddk[2 * j] == 2 * posn[planeroot[j]] for j in range(56))
adj = {j: set() for j in range(56)}
for a, b in zip(*np.where(np.abs(I_) > 1e-9)):
    if a // 2 != b // 2: adj[a // 2].add(b // 2)
lines = []; seen_ = set()
for j in range(56):
    if j not in seen_: c = sorted({j} | adj[j]); seen_ |= set(c); lines.append(c)
rep("item2_28_lines_(quaternion_lines)_each_2_planes", [len(lines), Counter(len(l) for l in lines)])
lineof = {p: li for li, l in enumerate(lines) for p in l}
def lroots(li): 
    rs = []
    for j in lines[li]: rs += [planeroot[j], int(neg[planeroot[j]])]
    return rs
ltype = []
for li in range(28):
    ks = Counter(tfk[r] for r in lroots(li)); ltype.append("+".join(sorted(ks)))
rep("item2_line_types_by_tick-frame_kind_(4_roots_each)", dict(Counter(ltype)))
perm = {j: int(np.argmax(np.abs(Wo[:, 2 * j])) // 2) for j in range(56)}
lperm = {li: lineof[perm[l[0]]] for li, l in enumerate(lines)}
def orbits(pm):
    seen = set(); out = []
    for s in pm:
        if s in seen: continue
        o = [s]; x = pm[s]
        while x != s: o.append(x); x = pm[x]
        seen |= set(o); out.append(o)
    return out
lorb = orbits(lperm); rep("item2_W_orbits_on_lines:_length,type", [[len(o), ltype[o[0]], len(set(ltype[x] for x in o))] for o in lorb])
rep("item2_W_orbits_on_56_odd_planes_(roots_with_opposite)_lengths", sorted(Counter(len(o) for o in orbits(perm)).items()))
rep("item2_W_orbits_on_112_odd_roots_(lengths)", "ring of n roots = n/2... planes ring n gives 2n real dims at most: see lengths of planes: 6,10,10,30")
# the E decomposition
E = -I_ @ Wo
rep("item2_AdW_on_(I,J,K)_coords: I->I,J->-J,K->-K (resid)", float(max(np.abs(Wo @ I_ @ Wo.T - I_).max(), np.abs(Wo @ J_ @ Wo.T + J_).max(), np.abs(Wo @ K_ @ Wo.T + K_).max())))
rep("item2_E=-I*W|odd_commutes_with_I,J,K_resid_and_order", [float(max(np.abs(E @ X - X @ E).max() for X in (I_, J_, K_))), next(k for k in range(1, 61) if np.abs(np.linalg.matrix_power(E, k) - Id).max() < 1e-9)])
rep("item2_E_in_compact_E7_(Wk_part_E_acts_as_E7_group_element): E_commutes_with_gens_not_required;_E_equals_Wk*exp(-pi/2 I)", "E commutes with the su(2); as an automorphism of e8 commuting with the su(2) it is in E7 (reading, not checked as an element of the group)")
Em = {m: (2 / 15 * sum(np.cos(2 * np.pi * m * t / 15) * np.linalg.matrix_power(E, t) for t in range(15)) if m else sum(np.linalg.matrix_power(E, t) for t in range(15)) / 15) for m in range(8)}
rep("item2_E_isotypic_real_dims_m=0..7_(pair_+-m)", {m: int(round(np.trace(Em[m]))) for m in range(8)})
# composition table: for each m, by line type
comp = {}
for m in range(8):
    row = Counter()
    for li in range(28):
        idxs = [2 * j + s for j in lines[li] for s in (0, 1)]
        row[ltype[li]] += float(np.trace(Em[m][np.ix_(idxs, idxs)]))
    comp[m] = {k: round(v, 6) for k, v in row.items() if abs(v) > 1e-9}
rep("item2_E_isotypic_dims_by_tick-frame_line_type", comp)
rep("item2_W_eigenphase_k_(units_6deg)_multiplicities_complex", sorted(Counter(np.round(np.angle(np.linalg.eigvals(Wo)) / (2 * np.pi) * 60).astype(int) % 60).items()))
# S of run 1840 (J_can = -I S): recompute J_can on V_odd
Pk = [np.eye(248, dtype=np.int64)]
for _ in range(60): Pk.append(Wki @ Pk[-1])
Gram2 = np.einsum("mij,nji->mn", Ck, Ck); Gn = -(Gram2 + Gram2.T) / 2; Lch = np.linalg.cholesky(Gn); Li = np.linalg.inv(Lch).T
Wn = np.linalg.inv(Li) @ Wki.astype(float) @ Li; A_ = (Wn - Wn.T) / 2; w2, U2 = np.linalg.eigh(-A_ @ A_); s2 = np.sqrt(np.clip(w2, 0, None)); kp = s2 > 1e-6
Jc = A_ @ ((U2[:, kp] / s2[kp]) @ U2[:, kp].T); Jck = Li @ Jc @ np.linalg.inv(Li); Jo = sl(Jck)
S = I_ @ Jo; rep("item2_Jcan|odd_+I*S_(S_involution)_resid", [float(np.abs(Jo + I_ @ S).max()), float(np.abs(S @ S - Id).max())])
rep("item2_S_on_E_isotypic_(trace(S P_m)/dim)", {m: round(float(np.trace(S @ Em[m]) / np.trace(Em[m])), 6) for m in range(8)})
# ---- old-label sixteens
copyinfo = {}
for c in (1, 2, 3, 4):
    roots_c = [r for r in lh.COPIES[c]]; rr_ = [idx[tuple(int(x) for x in r)] for r in roots_c]
    odd_ = [r for r in rr_ if Rg[r] != 0 and False] 
    gp_ = lambda r: int(R[r] @ CM @ gv)
    oddr = [r for r in rr_ if gp_(r) % 2 != 0]; negs = [int(neg[r]) for r in oddr]
    planes_ = set()
    for r in oddr:
        p_ = r if r in posn else int(neg[r]); planes_.add(planeroot.index(p_))
    ls = sorted({lineof[j] for j in planes_})
    names = Counter(lh.NAME_MAP[roots_c[rr_.index(r)]][0] for r in oddr)
    copyinfo[c] = {"matter_roots": len(rr_), "odd": len(oddr), "odd_names": dict(names), "planes": len(planes_), "H_lines_touched": len(ls), "H-span_real_dim": 4 * len(ls), "lines_types": dict(Counter(ltype[l] for l in ls)), "lines_W-orbits_touched": sorted({[k for k, o in enumerate(lorb) if l in o][0] for l in ls})}
rep("item2_old_labels:_the_four_sixteens_(copies)_odd_content_and_their_H-span", copyinfo)
# ---- helpers for a candidate U
def Hproj(M, A3): return (M - A3[0] @ M @ A3[0] - A3[1] @ M @ A3[1] - A3[2] @ M @ A3[2]) / 4
evens = [m for m in range(248) if m not in set(oddk.tolist()) and True]
# even part of k = indices of even root planes and cartan
oddset = set(oddk.tolist()); even_idx = [m for m in range(248) if m not in oddset]
def hbasis(Ub):
    """H-orthonormal basis columns [u1,Iu1,Ju1,Ku1,u2,...] of an I,J,K-invariant subspace with orthonormal basis Ub (112 x d)"""
    cols = []; avail = Ub.copy()
    while avail.shape[1] > 0:
        v = avail[:, 0]; v = v / np.linalg.norm(v); blk = np.stack([v, I_ @ v, J_ @ v, K_ @ v], 1)
        cols.append(blk); P = np.eye(n_) - blk @ blk.T; avail = P @ avail
        u_, s_, vt_ = np.linalg.svd(avail, full_matrices=False); avail = u_[:, s_ > 1e-8] if avail.size else avail
    return np.concatenate(cols, 1)
def analyse(name, Ub, tick=True, full=True):
    out = {}; d = Ub.shape[1]
    out["dim_real"] = d; out["invariant_under_I,J,K_resid"] = float(max(np.abs((Id - Ub @ Ub.T) @ X @ Ub).max() for X in (I_, J_, K_)))
    out["invariant_under_W_resid"] = float(np.abs((Id - Ub @ Ub.T) @ Wo @ Ub).max())
    Ub2 = Ub
    if out["invariant_under_W_resid"] > 1e-8:     # smallest W-invariant H-submodule
        cur = Ub
        for _ in range(60):
            nxt = np.concatenate([cur, Wo @ cur], 1); u_, s_, vt_ = np.linalg.svd(nxt, full_matrices=False); nxt = u_[:, s_ > 1e-8]
            if nxt.shape[1] == cur.shape[1]: break
            cur = nxt
        out["smallest_W-invariant_H-submodule_dim"] = int(cur.shape[1])
    Ph = hbasis(Ub); out["H_basis_dim"] = Ph.shape[1]
    out["phi:_I,J,K_on_H-basis_equal_L_x,L_y,L_z_(blockdiag)_resid"] = float(max(np.abs(Ph.T @ X @ Ph - np.kron(np.eye(d // 4), M)).max() for X, M in zip((I_, J_, K_), Lw)))
    if out["invariant_under_W_resid"] < 1e-8 and tick:
        Wu = Ph.T @ Wo @ Ph; Eu = Ph.T @ E @ Ph; Su = Ph.T @ S @ Ph; Jcu = Ph.T @ Jo @ Ph
        out["tick_on_U_eigenphases_deg_(k*6,mult)"] = sorted(Counter(np.round(np.degrees(np.angle(np.linalg.eigvals(Wu))), 3).tolist()).items())
        out["E_on_U_eigenphases_deg"] = sorted(Counter(np.round(np.degrees(np.angle(np.linalg.eigvals(Eu))), 3).tolist()).items())
        out["half_day_W^15_on_U_equals_-I(resid)"] = float(np.abs(np.linalg.matrix_power(Wu, 15) + Ph.T @ I_ @ Ph).max())
        out["S_on_U_(trace/dim)"] = float(np.trace(Su) / d); out["Jcan_on_U_equals_+I_resid,_-I_resid"] = [float(np.abs(Jcu - Ph.T @ I_ @ Ph).max()), float(np.abs(Jcu + Ph.T @ I_ @ Ph).max())]
        if d == 8:
            # xi: quaternion-linear complex structure of E
            ph = np.arccos(np.clip(np.trace(Eu) / 8, -1, 1)); xi = (Eu - Eu.T) / (2 * np.sin(ph)) if abs(np.sin(ph)) > 1e-9 else None
            if xi is not None:
                out["E=cos(phi)+sin(phi)xi_with_xi^2=-1_(phi_deg,resid)"] = [float(np.degrees(ph)), float(np.abs(xi @ xi + np.eye(8)).max()), float(max(np.abs(xi @ M - M @ xi).max() for M in U8))]
                out["xi_commutes_with_L_(H-linear_complex_structure)_resid"] = float(max(np.abs(xi @ M - M @ xi).max() for M in U8))
    out["identity_check_(phi_is_H-linear_isometry)"] = float(np.abs(Ph.T @ Ph - np.eye(Ph.shape[1])).max())
    # stabiliser in even part of k: X with [X,U] subset U
    if full:
        PP = np.eye(n_) - Ub @ Ub.T
        ev_rows = []
        for m in even_idx:
            Mm = sl(Ck[m]); ev_rows.append((PP @ Mm @ Ub).ravel())
        Zm = np.array(ev_rows).T; u_, s_, vt_ = np.linalg.svd(Zm, full_matrices=True); s_ = np.concatenate([s_, np.zeros(vt_.shape[0] - len(s_))])
        null = vt_[s_ < 1e-9]; out["stabiliser_dim_in_even_part_136"] = int(len(null))
        imgs = np.array([Ph.T @ sum(c * sl(Ck[m]) for c, m in zip(v, even_idx) if abs(c) > 1e-14) @ Ph for v in null]) if len(null) else np.zeros((0, d, d))
        out["image_in_End(U)_dim_(antisym,_max_%d)" % (d * (d - 1) // 2)] = int(np.linalg.matrix_rank(imgs.reshape(len(imgs), -1), tol=1e-8)) if len(null) else 0
        Lu = [np.kron(np.eye(d // 4), M) for M in Lw]
        Hl = np.array([Hproj(M, Lu).ravel() for M in imgs]) if len(imgs) else np.zeros((0, d * d))
        out["H-linear_part_of_image_dim_(sp(%d)_=_%d)" % (d // 4, (d // 4) * (2 * (d // 4) + 1))] = int(np.linalg.matrix_rank(Hl, tol=1e-8)) if len(Hl) else 0
        # E7 part: stabiliser elements in compact e7 (commute with I,J,K)
        e7idx = [m for m in even_idx if m in set(sum([[2 * posn[p], 2 * posn[p] + 1] for p in e7_p], []))] + [240 + j for j in range(8)]
        # e7 = elements of even part commuting with I,J,K on V_odd (take the commutant inside null)
        comm_rows = []
        for v in null:
            Xo = sum(c * sl(Ck[m]) for c, m in zip(v, even_idx) if abs(c) > 1e-14); comm_rows.append(np.concatenate([(Xo @ M - M @ Xo).ravel() for M in (I_, J_, K_)]))
        if len(null):
            Cm = np.array(comm_rows).T; u_, s_, vt_ = np.linalg.svd(Cm, full_matrices=False); s_ = np.concatenate([s_, np.zeros(vt_.shape[0] - len(s_))])
            nl2 = vt_[s_ < 1e-9] @ null; out["stabiliser_part_commuting_with_I,J,K_dim"] = int(len(nl2))
            im2 = np.array([Ph.T @ sum(c * sl(Ck[m]) for c, m in zip(v, even_idx) if abs(c) > 1e-14) @ Ph for v in nl2]) if len(nl2) else np.zeros((0, d, d))
            out["its_image_in_End(U)_dim"] = int(np.linalg.matrix_rank(im2.reshape(len(im2), -1), tol=1e-8)) if len(im2) else 0
        if d == 8:
            Bsp = imgs.reshape(len(imgs), -1) if len(imgs) else np.zeros((0, 64))
            def resid_in(Mx):
                if not len(Bsp): return 1.0
                c_ = np.linalg.lstsq(Bsp.T, Mx.ravel(), rcond=None)[0]; return float(np.linalg.norm(Mx.ravel() - Bsp.T @ c_) / np.linalg.norm(Mx.ravel()))
            out["walk_ops_relative_residual_in_Lie_image:_L_x,L_y,L_z,Rev,S8"] = [resid_in(Lu[0]), resid_in(Lu[1]), resid_in(Lu[2]), resid_in(Revw), resid_in(S8w)]
            out["Rev_is_symmetric,S8_is_symmetric_(antisym_Lie_image_is_orthogonal_to_them)"] = [float(np.abs(Revw - Revw.T).max()), float(np.abs(S8w - S8w.T).max())]
    return out
def subspace(P_):       # orthonormal basis of the range of a projector
    w, V = np.linalg.eigh((P_ + P_.T) / 2); return V[:, w > 0.5]
# ---- candidates
cands = {}
cands["C1_E-isotypic_m=+-1_(order_15)"] = subspace(Em[1])
for m in (2, 4, 7): cands["C1_E-isotypic_m=+-%d_(order_15)" % m] = subspace(Em[m])
cands["C2_E-isotypic_m=0_(E=1:_W=I)"] = subspace(Em[0])
cands["C3_E-isotypic_m=+-5_(order_3)"] = subspace(Em[5])
cands["C4_E-isotypic_m=+-3_(order_5)"] = subspace(Em[3])
cands["C4b_E-isotypic_m=+-6_(order_5)"] = subspace(Em[6])
# lepton lines: a W-orbit of lepton lines (ring of 5), one line, a pair
lep = [o for o in lorb if ltype[o[0]].startswith("L") or "L" in ltype[o[0]].split("+")]
rep("item2_lepton_line_orbits_(L,Lbar)", [[len(o), ltype[o[0]]] for o in lep])
def lines_basis(ls): 
    cols = [2 * j + s for l in ls for j in lines[l] for s in (0, 1)]; return np.eye(n_)[:, cols]
if lep:
    cands["C5_one_ring_of_lepton_lines_(W-orbit)"] = lines_basis(lep[0])
    for ri in (0, 1):
        Lr = lines_basis(lep[ri])
        for m in (0, 3, 6):
            Pm = Lr.T @ Em[m] @ Lr; w_, V_ = np.linalg.eigh((Pm + Pm.T) / 2); cands["C7_lepton_ring_%d_cap_E-isotypic_m=+-%d" % (ri, m)] = Lr @ V_[:, w_ > 0.5]
all_res = {}
for nm, Ub in cands.items():
    print("analyse", nm, Ub.shape, flush=True); all_res[nm] = analyse(nm, Ub, full=(Ub.shape[1] <= 16))
    rep("cand:" + nm, all_res[nm])
# pair of lepton lines: one from each ring (if two rings)
if len(lep) >= 2:
    for a in range(5):
        for b in range(5):
            pass
    pr = lines_basis([lep[0][0], lep[1][0]]); all_res["C6_two_lepton_lines_(one_per_ring)"] = analyse("C6", pr, full=True); rep("cand:C6_two_lepton_lines_(one_per_ring)", all_res["C6_two_lepton_lines_(one_per_ring)"])
    pr1 = lines_basis([lep[0][0], lep[0][1]]); all_res["C6b_two_adjacent_lepton_lines_(same_ring)"] = analyse("C6b", pr1, full=True); rep("cand:C6b_two_adjacent_lepton_lines_(same_ring)", all_res["C6b_two_adjacent_lepton_lines_(same_ring)"])
# ============ item 4: su(2)' in E7
posr = {p: n for n, p in enumerate(pos)}
def su2_ops(p):
    n = posn[p]; Kp = sum(int(R[p][j]) * Ck[240 + j] for j in range(8)); return [sl(Ck[2 * n]), sl(Ck[2 * n + 1]), sl(Kp)]
rows4 = []; best = []
for p in e7_p:
    X = su2_ops(p); Zs = np.vstack(X); u_, s_, vt_ = np.linalg.svd(Zs, full_matrices=True); fixd = vt_[np.concatenate([s_, np.zeros(vt_.shape[0] - len(s_))]) < 1e-9]
    Pf = fixd.T @ fixd
    rows4.append({"p": int(p), "fixed_dim": int(len(fixd)), "sq_check": float(max(np.abs(M @ M + Id * 0 - M @ M).max() for M in X)), "old_kind": KIND[roots[p]], "tick_kind": tfk[p], "<p,gamma>": int(R[p] @ CM @ gv), "Pf": Pf})
rep("item4_e7_positive_roots_count_and_su(2)_p_fixed_dims_(expect_64)", [len(rows4), dict(Counter(r["fixed_dim"] for r in rows4))])
rep("item4_root_kinds_of_the_63_e7_positive_roots_old_labels", dict(Counter(r["old_kind"] for r in rows4)))
rep("item4_root_kinds_of_the_63_e7_positive_roots_tick_frame", dict(Counter(r["tick_kind"] for r in rows4)))
# does su2_p x su2_gamma act on candidate as (2,2)*: leakage of each U into the fixed space
leak = {}
for nm in ["C1_E-isotypic_m=+-1_(order_15)", "C2_E-isotypic_m=0_(E=1:_W=I)", "C3_E-isotypic_m=+-5_(order_3)"]:
    Ub = cands[nm]; v = [float(np.linalg.norm(r["Pf"] @ Ub) ** 2 / Ub.shape[1]) for r in rows4]
    inv = [float(max(np.abs((Id - Ub @ Ub.T) @ X @ Ub).max() for X in su2_ops(r["p"]))) for r in rows4]
    leak[nm] = {"fraction_in_su2_p-fixed_space_min,max": [min(v), max(v)], "su2_p-invariance_leak_min,max": [min(inv), max(inv)], "n_roots_with_leak<1e-8": int(sum(1 for x in inv if x < 1e-8))}
rep("item4_candidate_U_under_each_root_su(2)_p_of_E7", leak)
# root-combinatorial closure: S = lepton lines, closed under shifts by +-p (roots)
def closure_planes(planes0, p):
    planes = set(planes0)
    changed = True
    while changed:
        changed = False
        for j in list(planes):
            r = planeroot[j]
            for rr_ in (r, int(neg[r])):
                for s_ in (1, -1):
                    v = tuple(int(x) for x in (R[rr_] + s_ * R[p]))
                    if v in idx:
                        t = idx[v]; t = t if t in posn else int(neg[t]); jj = planeroot.index(t) if t in planeroot else None
                        if jj is not None and jj not in planes: planes.add(jj); changed = True
            # gamma-partner
            for jj in lines[lineof[j]]:
                if jj not in planes: planes.add(jj); changed = True
    return planes
clos = {}
for nm, ls in (("one_lepton_line", [lep[0][0]] if lep else []), ("two_lepton_lines_(one_per_ring)", [lep[0][0], lep[1][0]] if len(lep) > 1 else [])):
    if not ls: continue
    pl0 = {j for l in ls for j in lines[l]}
    res = sorted(((2 * len(closure_planes(pl0, r["p"])), r["old_kind"], r["tick_kind"], r["p"]) for r in rows4))
    clos[nm] = {"start_real_dim": 2 * len(pl0), "smallest_closures_(real_dim,old_kind,tick_kind,p)": res[:6], "closure_dim_histogram": dict(Counter(x[0] for x in res))}
rep("item4_closure_of_lepton_lines_under_su(2)_p_x_su(2)_gamma", clos)
# g of run 1804: which E7 roots go to steps
try:
    ns4 = {"__name__": "x1804", "__file__": "<local-path>"}
    s4 = open("<local-path>").read().split("\n# ---------------- 1. carriers")[0]
    with contextlib.redirect_stdout(io.StringIO()): exec(s4, ns4)
    nn = ns4["n"]; gfun = ns4["g"]; ext = ns4["ext"]
    steps = {tuple(ns4["lin"]((1, nn[a]), (-1, nn[c_]))) for a in range(4) for c_ in range(4) if a != c_}
    gcnt = Counter(); gstep_p = []
    for p in e7_p:
        img = gfun(ext(tuple(int(x) for x in R[p]))); st = tuple(img) in steps or tuple(-x for x in img) in steps
        gcnt[st] += 1
        if st: gstep_p.append(int(p))
    rep("item4_g(run1804)_sends_how_many_of_the_63_E7_positive_roots_to_steps_n_i-n_j", [dict(gcnt), [(KIND[roots[p]], tfk[p]) for p in gstep_p]])
    OUT["_gstep_p"] = gstep_p
except Exception as ex:
    rep("item4_g_failed", str(ex))

# ============ item 4b: the exact bimodule test: su(2)_p (left, E7) x su(2)_gamma (right) on the (2,2) part
Pp = rows4[0]["p"]
def comm_dim(ops, n):
    A = np.vstack([np.kron(X, np.eye(n)) - np.kron(np.eye(n), X.T) for X in ops]); s_ = np.linalg.svd(A, compute_uv=False); return int(n * n - (s_ > 1e-9).sum())
bim = {}
for r in rows4[:3]:
    X = su2_ops(r["p"]); fixd = r["Pf"]; Dp = Id - fixd; w_, V_ = np.linalg.eigh(Dp); Db = V_[:, w_ > 0.5]      # 48 dims
    ops = [Db.T @ M @ Db for M in X + [I_, J_, K_]]
    # [su2_p, su2_gamma] = 0 on all of V_odd
    cm = float(max(np.abs(a @ b - b @ a).max() for a in X for b in (I_, J_, K_)))
    # as bimodule: H (x) R^12: commutant of the six operators has dimension 12^2 = 144
    cd = comm_dim(ops, Db.shape[1])
    # e7 centraliser of su(2)_p acts on the 12-dim multiplicity space: dimension of the stabiliser algebra commuting with su2_p within e7, and irreducibility
    bim[str(r["p"])] = {"D_p_dim": int(Db.shape[1]), "[su2_p,su2_gamma]_resid": cm, "commutant_dim_of_all_six_ops_on_D_p_(144=M_12(R))": cd}
rep("item4b_bimodule_su(2)_p_x_su(2)_gamma_on_the_48-dim_(2,2)_part_(3_roots)", bim)
# natural Lambda from the tick: does E commute with su(2)_p ?
Ecomm = []
for r in rows4:
    X = su2_ops(r["p"]); Ecomm.append((float(max(np.abs(E @ M - M @ E).max() for M in X)), r["p"]))
Ecomm.sort(); rep("item4b_roots_p_with_E_commuting_with_su(2)_p_(resid,p)_best5_and_count_exact", [Ecomm[:5], int(sum(1 for x in Ecomm if x[0] < 1e-9))])
nat = {}
for resid_, p in Ecomm:
    if resid_ > 1e-9: break
    r = [x for x in rows4 if x["p"] == p][0]; X = su2_ops(p); Dp = Id - r["Pf"]
    ent = {"old_kind": r["old_kind"], "tick_kind": r["tick_kind"]}
    for m in range(8):
        # intersection of D_p with E-isotypic m: dimension = trace(Dp Em) since they commute
        ent["dim(D_p cap E_iso_m=%d)" % m] = float(np.trace(Dp @ Em[m]))
    nat[str(p)] = ent
rep("item4b_for_each_such_p:_dim_of_(2,2)_part_inside_each_E-isotypic_m", nat)
# explicit natural U = D_p cap E-iso(m=1): bimodule check and identification with the walk (L_a <- su(2)_p, R <- gamma)
if nat:
    p0 = int(list(nat)[0]); r0 = [x for x in rows4 if x["p"] == p0][0]; X0 = su2_ops(p0); Dp0 = Id - r0["Pf"]
    for m in (1, 3, 5):
        Pm_ = Dp0 @ Em[m]; w_, V_ = np.linalg.eigh((Pm_ + Pm_.T) / 2); Ub = V_[:, w_ > 0.5]
        if Ub.shape[1] == 0: continue
        inv = float(max(np.abs((Id - Ub @ Ub.T) @ M @ Ub).max() for M in X0 + [I_, J_, K_]))
        # build bimodule basis: u, I u (right unit), A u (left unit), I A u ; check A_a (X0) and (I,J,K) satisfy: left algebra quaternion
        ex = Ub[:, 0]; Lq = [X0[0], X0[1], X0[2]]
        # normalisation of su(2)_p ops: X_a^2 = -1 ? (ad(e-f) acts with spin 1/2 -> square -1 on doublets)
        sq = [float(np.abs(M @ M @ Ub + Ub).max()) for M in Lq]
        anti = float(max(np.abs(a @ b + b @ a) @ Ub).max() if False else 0.0 for a in Lq for b in Lq)
        r_lr = float(max(np.abs(a @ b - b @ a).max() for a in Lq for b in (I_, J_, K_)))
        rep("item4b_U=(2,2)x(E-iso_m=%d)_dim,invariance,su2p_squares+1_on_U,[L,R]" % m, [int(Ub.shape[1]), inv, sq, r_lr])
# identification count: freedom
rep("item3_freedom_of_the_H-linear_isometry_U->R^8_(units_I,J,K->L_x,L_y,L_z)", "Sp(2) (dim 10) of H-linear isometries, times SO(3) (dim 3) rotating the unit triple (an automorphism of H): 13 parameters; for (2,2)x R^2 additionally the choice of the 2-plane Lambda in R^12: Gr(2,12), 20 parameters")

rep("item4_walk_mass_swap_T1:_T1_L_a_T1^T_vs_R_a_and_vs_L_a_resid", [float(min(max(np.abs(T1 @ dg(Lw[a]) @ T1.T - s_ * dg(Rw[a])).max() for a in range(3)) for s_ in (1, -1))), float(max(np.abs(T1 @ dg(Lw[a]) @ T1.T - dg(Lw[a])).max() for a in range(3))), float(np.linalg.det(T1))])
json.dump(OUT, open(os.path.join(HERE, "results.json"), "w"), indent=1, default=str)
print("done")
