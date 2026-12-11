"""Run 2076: SU(3)_c Symmetry Audit, c25 Origin Scan (E8..E38), & Invariant Audit."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys, time, math, itertools, warnings
from fractions import Fraction as Fr
warnings.filterwarnings('ignore')
sys.dont_write_bytecode = True
import numpy as np, scipy.linalg as la
from scipy.optimize import least_squares

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path: sys.path.insert(0, ROOT)
import sims.neu_lib as nl
from sims.run2054.run import P0, Pc, Pcp, P10_ORD, H_UP_ALL, H_DN_ALL, B_RAW, sym_op, mk_m, neu_solve_from_basis, eval_from_mats, score17, NAMES17
from sims.run2057.run import NUFIT24, SIGMA17_PDG, get_sm_3L_Mt, _make_tier1_ctx
from sims.run2058.run import PHI_GOLD, LN38_EXACT
from sims.run2059.run import LAM38, LAM38_P6

C25_REF = 0.535474

def eigs_kpm(N, R8):
    CN = np.array(nl.pl.spacetime.cartan(N), float)
    ev, V = np.linalg.eig(nl.pl.cox_f(CN, nl.pl.std_ord(N)))
    im = int(np.argmax(ev.real)); inm = int(np.argmin(np.abs(ev - 1.0 / ev[im].real)))
    vp, vm = V[:, im].real, V[:, inm].real; vm /= float(vp @ CN @ vm)
    kpv, kmv = (CN @ vm)[:8], (CN @ vp)[:8]
    if float(R8[0] @ kpv) < 0: kpv, kmv = -kpv, -kmv
    return float(ev[im].real), np.abs(R8 @ kpv), np.abs(R8 @ kmv)

def rand_su3(rng):
    Z = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
    Q, R = np.linalg.qr(Z); Q *= np.diag(R) / np.abs(np.diag(R))
    return Q * (np.linalg.det(Q) ** (-1.0 / 3.0))

def part1_su3_check(d8, R8, idx_DC):
    print("=== PART 1: SU(3)_c Symmetry Check Across c=0,1,2 & Q13.brk_mean ===")
    C13, _, PR13 = nl.ops['pockets'][13]
    M13 = (R8 @ (C13 @ PR13)[:8, :8] @ R8.T).real
    dM13 = M13 - sym_op(M13).real
    ds = np.diag(dM13)[idx_DC]; da = np.abs(ds); brk_mean = da.mean(axis=0)
    for c in range(3):
        print(f"  Q13.brk c={c} signed={np.round(ds[c],6)} frac={[str(Fr(x).limit_denominator(2520)) for x in ds[c]]} | abs={np.round(da[c],6)}")
    print(f"  Q13.brk_mean = {np.round(brk_mean,8)} = {[str(Fr(x).limit_denominator(2520)) for x in brk_mean]}")
    print(f"  W10 cycle sum_c(ds)={np.max(np.abs(ds.sum(axis=0))):.2e} | max|brk_mean - 8/63*[4,3,5]|={np.max(np.abs(brk_mean - (8/63)*np.array([4,3,5]))):.2e}")

    s3_err_brk = max(np.max(np.abs(da[list(p)].mean(axis=0) - brk_mean) / brk_mean) for p in itertools.permutations(range(3)))
    cd_ref = -math.log(LAM38_P6 / C25_REF) / (8.0 / 63.0)
    Z_ref = np.array([C25_REF, 1.0, 1.0]) * np.exp(-cd_ref * (brk_mean - brk_mean[0]))
    s3_err_Z = max(np.max(np.abs(np.array([C25_REF, 1.0, 1.0]) * np.exp(-cd_ref * (da[list(p)].mean(axis=0) - da[list(p)].mean(axis=0)[0])) - Z_ref) / Z_ref) for p in itertools.permutations(range(3)))
    print(f"  S3 perm rel_diff: Q13.brk_mean={s3_err_brk:.2e}, Z_dc={s3_err_Z:.2e}")

    B0s, Msss, ts = _make_tier1_ctx()
    v0 = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': C25_REF})[0][:, 0]
    Hu = B_RAW['38'] + C25_REF * B_RAW['25']
    U5c = [mk_m(Hu, nl.get_pl(d8['QUc'][c], Pc+list(P0)), nl.get_pl(d8['UCc'][c], Pc+list(P0)), H_UP_ALL, v0) for c in range(3)]
    D5c = [mk_m(Hu, nl.get_pl(d8['QDc'][c], Pc+list(P0)), nl.get_pl(d8['DCc'][c], P10_ORD), H_DN_ALL, v0, 'N_sym', None, nl.get_pl(d8['QUc'][c], Pc+list(P0))) for c in range(3)]
    svU0, svD0 = la.svdvals(U5c[0]), la.svdvals(D5c[0])
    c_sv_err = max(max(np.max(np.abs(la.svdvals(U5c[c])-svU0)/svU0), np.max(np.abs(la.svdvals(D5c[c])-svD0)/svD0)) for c in (1, 2))
    U15, D15 = np.kron(np.eye(3), U5c[0]), np.kron(np.eye(3), D5c[0])
    sU15, sD15 = la.svdvals(U15), la.svdvals(D15)
    rng = np.random.default_rng(2076)
    dM_cols = [dM13[np.ix_(idx_DC[:, j], idx_DC[:, j])] for j in range(3)]
    tr2_ref = np.array([math.sqrt(np.trace(M @ M).real / 3.0) for M in dM_cols])
    nuc_ref = np.array([np.sum(np.abs(np.linalg.eigvalsh(0.5*(M+M.T)))) / 3.0 for M in dM_cols])
    su3_UD_err = su3_Z_err = su3_brk_err = su3_tr_err = 0.0
    for _ in range(20):
        V = rand_su3(rng)
        su3_UD_err = max(su3_UD_err, np.max(np.abs(la.svdvals(np.kron(V,np.eye(5))@U15@np.kron(V.conj().T,np.eye(5)))-sU15)/sU15),
                         np.max(np.abs(la.svdvals(np.kron(V,np.eye(5))@D15@np.kron(V.conj().T,np.eye(10)))-sD15)/sD15))
        su3_Z_err = max(su3_Z_err, np.max(np.abs(np.sort(la.svdvals(np.kron(V,np.diag(Z_ref))@np.kron(V.conj().T,np.eye(3))))-np.sort(np.repeat(Z_ref,3)))/np.sort(np.repeat(Z_ref,3))))
        su3_brk_err = max(su3_brk_err, np.max(np.abs(np.array([np.mean(np.abs(np.diag(V@M@V.conj().T))) for M in dM_cols])-brk_mean)/brk_mean))
        su3_tr_err = max(su3_tr_err, np.max(np.abs(np.array([math.sqrt(np.trace((V@M@V.conj().T)@(V@M@V.conj().T)).real/3.0) for M in dM_cols])-tr2_ref)/tr2_ref))
    print(f"  Per-colour U5(c),D5(c) svd rel_diff={c_sv_err:.2e} | SU(3) rot (U5,D5)={su3_UD_err:.2e}, (Z_dc x I3)={su3_Z_err:.2e}")
    print(f"  dM13_col SU(3) rot: mean|diag|={su3_brk_err:.3f} (NOT SU(3)-inv!) | sqrt(tr/3)={su3_tr_err:.2e}")
    print(f"  True SU(3) norms of dM13_col: rms_tr={np.round(tr2_ref,5)} | nuc/3={np.round(nuc_ref,5)} (non-arithmetic!)")
    return brk_mean, ts, B0s, Msss

def part2_c25_scan(d8, R8, idx_DC, brk_mean, ts, B0s, Msss):
    print("\n=== PART 2: SU(3)_c-Symmetric Origin Scan for c25 ~ 0.5355 (E8..E38) ===")
    idx_L0 = np.array([nl.INDEX[nl.L0[p]] for p in Pcp], int)
    idx_LM = np.array([nl.INDEX[r] for p in Pcp for r in d8['LM'] if d8['places'][r] == p], int)
    idx_EC = np.array([nl.INDEX[r] for p in Pc for r in d8['EC'] if d8['places'][r] == (p,)], int)
    idx_QU, idx_QD, idx_UC = [np.array([[nl.INDEX[r] for p in Pc for r in d8[k][c] if d8['places'][r] == (p,)] for c in range(3)], int) for k in ('QUc','QDc','UCc')]
    sym_feats = []
    def add_mat(nm, M_raw):
        Ms = sym_op(M_raw).real; dM = M_raw.real - Ms
        for snm, idx, is_p in (('L0', idx_L0, True), ('LM', idx_LM, True), ('EC', idx_EC, False)):
            sym_feats.append((f"{nm}.{snm}_sym", np.abs(np.diag(Ms)[idx]), is_p))
            sub = np.abs(Ms[np.ix_(idx, idx)])
            if np.min(np.diag(sub)) > 1e-9:
                sym_feats.append((f"{nm}.{snm}_off/dg", np.array([sub[0,1],sub[0,2],sub[1,2]])/np.array([math.sqrt(sub[0,0]*sub[1,1]),math.sqrt(sub[0,0]*sub[2,2]),math.sqrt(sub[1,1]*sub[2,2])]), True))
        for snm, i3, is_p in (('DC', idx_DC, True), ('QU', idx_QU, False), ('QD', idx_QD, False), ('UC', idx_UC, False)):
            sym_feats.append((f"{nm}.{snm}_sym", np.abs(np.diag(Ms)[i3[0]]), is_p))
            sym_feats.append((f"{nm}.{snm}_mn", np.abs(np.diag(M_raw.real)[i3]).mean(axis=0), is_p))
            sym_feats.append((f"{nm}.{snm}_Frob", np.array([math.sqrt(np.trace(M_raw[np.ix_(i3[:,j],i3[:,j])].real@M_raw[np.ix_(i3[:,j],i3[:,j])].real.T)/3) for j in range(3)]), is_p))
            sym_feats.append((f"{nm}.{snm}_dFrob", np.array([math.sqrt(np.trace(dM[np.ix_(i3[:,j],i3[:,j])]@dM[np.ix_(i3[:,j],i3[:,j])].T)/3) for j in range(3)]), is_p))
    for nm, M in [("Q8_C8", R8@nl.d8['C8']@R8.T), ("Q38", R8@nl.ops['Q_K8inv']@R8.T), ("Q38_2", R8@nl.ops['Q_K8inv2']@R8.T)] + \
                 [(f"Q{N}", R8@(CN@PR)[:8,:8]@R8.T) for N,(CN,_,PR) in nl.ops['pockets'].items()] + [(f"H_{k}", nl.H_BASE[k]) for k in ('13_J13','18_J18','25_J25','K8inv')]:
        add_mat(nm, M)
    v0 = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': C25_REF})[0][:, 0]
    for snm, T in (('U', ts['TU']), ('D', ts['TD']), ('L', ts['TL'])):
        M5 = np.tensordot(np.conj(v0) if snm=='U' else v0, T, (0, 0))
        sym_feats.append((f"Schur.{snm}33_col", la.norm(M5[:3,:3], axis=0), snm=='D'))
        sym_feats.append((f"Schur.{snm}ss_col", la.norm(M5[:3,3:]@la.pinv(M5[3:,3:])@M5[3:,:3], axis=0), snm=='D'))
    sym_feats.append(("Neu.B0_Pcp", la.norm((B0s['38']+C25_REF*B0s['25'])[:3,:], axis=1), True))
    lams = {}
    for N in range(13, 39):
        lamN, kp, km = eigs_kpm(N, R8); lams[N] = lamN
        for knm, arr in ((f"E{N}_kp", kp), (f"E{N}_km", km)):
            for snm, idx, is_p in (('L0',idx_L0,True),('LM',idx_LM,True),('EC',idx_EC,False)): sym_feats.append((f"{knm}.{snm}", arr[idx], is_p))
            for snm, i3, is_p in (('DC',idx_DC,True),('QU',idx_QU,False),('QD',idx_QD,False),('UC',idx_UC,False)): sym_feats.append((f"{knm}.{snm}_mn", arr[i3].mean(axis=0), is_p))
    hits = []
    for nm, v, is_p in sym_feats:
        if np.min(v) <= 1e-9: continue
        lbls = ('v12/v13','v12/v23','v12/mn13_23','v13/v23','v23/v13','sqrt(v12/v13)') if is_p else ('p1/p2','p1/p3','p1/mn23','p2/p3','p3/p2','sqrt(p1/p2)')
        for rnm, rv in zip(lbls, (v[0]/v[1], v[0]/v[2], v[0]/(0.5*(v[1]+v[2])), v[1]/v[2], v[2]/v[1], math.sqrt(v[0]/v[1]))):
            if abs(rv/C25_REF - 1.0) < 0.015: hits.append((abs(rv/C25_REF-1.0), nm, rnm, rv, v))
    hits.sort(key=lambda x: x[0])
    print("  Top SU(3)-sym tower ratios within 1.5% of c25=0.535474 (min(v)>1e-9):")
    for _, nm, rnm, rv, v in hits[:10]: print(f"    {nm:20s} {rnm:14s} = {rv:.6f} ({(rv/C25_REF-1)*100:+.3f}%) | v={np.round(v,5)}")
    CN25, _, PR25 = nl.ops['pockets'][25]
    d25 = np.abs(np.diag((R8 @ (CN25 @ PR25)[:8, :8] @ R8.T).real))[idx_DC]
    for c in range(3): v = d25[c]; print(f"  Contrast Q25.DC c={c}: v={np.round(v,5)}, v12/mn13_23={v[0]/(0.5*(v[1]+v[2])):.6f}")
    v = d25.mean(axis=0); print(f"  Contrast Q25.DC_mn : v={np.round(v,5)}, v12/mn13_23={v[0]/(0.5*(v[1]+v[2])):.6f}")

    tgt, (g1, g2, g3, _, _) = get_sm_3L_Mt(1e16, True)
    a1, a2, a3 = g1*g1/(4*math.pi), g2*g2/(4*math.pi), g3*g3/(4*math.pi); lam18 = lams[18]; step = brk_mean[0] - brk_mean[2]
    cands = [("15/28", 15/28), ("sqrt(3)/(2*phi)", math.sqrt(3)/(2*PHI_GOLD))] + [(f"{h[1]}:{h[2]}", h[3]) for h in hits[:3]]
    print("  E18 + Z_dc(Q13.brk_mean) 3p fit [M2, au_pi, ad_pi] (xiu=14, M1=M2^(1+lam18)):")
    def eval_fit(c25, M2, au_pi, ad_pi):
        rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25}); U10, Unu, r21, _ = rn; v0, v8 = U10[:,0], U10[:,8]; M1 = M2**(1.0+lam18)
        vd = v0 + (-1.0/M1)*v8; vd /= la.norm(vd); U5 = np.tensordot(np.conj(v0),ts['TU'],(0,0)); D5 = np.tensordot(vd,ts['TD'],(0,0)); L5 = np.tensordot(v0,ts['TL'],(0,0))
        s10 = np.array([1.0/M1, 1.0/M2, 1.0]); sdc = np.array([c25,1.0,1.0])*np.exp(-(math.log(LAM38_P6/c25)/step)*(brk_mean-brk_mean[0]))
        Uc = (s10[:,None]*s10[None,:])*(U5[:3,:3] - 14.0*np.exp(1j*au_pi*math.pi)*(U5[:3,3:5]@la.inv(U5[3:5,3:5])@U5[3:5,:3]))
        Dc = (s10[:,None]*sdc[None,:])*(D5[:3,:3] - np.exp(1j*ad_pi*math.pi)*(D5[:3,3:]@la.pinv(D5[3:,3:])@D5[3:,:3]))
        Lc = s10[:,None]*(L5[:3,:3] - np.exp(-1j*(au_pi+ad_pi)*math.pi)*(L5[:3,3:]@la.pinv(L5[3:,3:])@L5[3:,:3]))
        _, f16, pr16, dck, _ = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt, math.pi); m17, _ = score17(f16, dck, NUFIT24['d_ckm'])
        dt = math.log(dck/NUFIT24['d_ckm']) if dck > 5 else -5 - (5-dck)/50
        pulls = np.append(np.log(np.maximum(pr16/tgt, 1e-12))/SIGMA17_PDG[:16], dt/SIGMA17_PDG[16])
        return float(np.sum(pulls**2)), m17, pulls
    for cnm, cv in cands:
        opt = least_squares(lambda p: eval_fit(cv, *p)[2], [21.16, -0.521, 0.309], bounds=([18,-0.8,0.1],[25,-0.2,0.5]), max_nfev=120)
        chi2, m17, pulls = eval_fit(cv, *opt.x); wp = int(np.argmax(np.abs(pulls)))
        print(f"    c25={cnm:28s} ({cv:.6f}): chi2={chi2:6.3f} max17={m17:.4f} wp={NAMES17[wp]}({pulls[wp]:+.2f}s) M2={opt.x[0]:.4f}")
    return lams, (a1, a2, a3)

def part3_invariant_audit(lams, alphas):
    print("\n=== PART 3: Invariant Audit of c_d, 9*pi/4, and (59/8)*ln(phi) ===")
    lam18, a1, a2, a3 = lams[18], *alphas; _, kp18, _ = eigs_kpm(18, nl.d8['R_ARR'])
    dL23 = float(kp18[nl.INDEX[[r for r in nl.S20_L if nl.d8['places'][r]==('1','2')][0]]])
    for lbl, cv in [("c25_ref", C25_REF), ("15/28", 15/28), ("s3/(2phi)", math.sqrt(3)/(2*PHI_GOLD))]:
        B = LAM38_P6 / cv; print(f"  Exact cd(Q13.brk_mean) [{lbl:9s}]: B={B:.6f}, cd=-(63/8)*ln(B)={-(63/8)*math.log(B):.6f} (fit=-18.198)")
    basis = {'1':1.0,'pi':math.pi,'ln(phi)':math.log(PHI_GOLD),'phi':PHI_GOLD,'ln(lam18)':math.log(lam18),'ln(lam38)':LN38_EXACT,
             'lam18':lam18,'lam38':LAM38,'dL23':dL23,'1/a1':1/a1,'1/a2':1/a2,'1/a3':1/a3,'ln(detC18)':math.log(9.0)}
    rng = np.random.default_rng(76)
    for nm, tv, emp in [("9*pi/4 (vs lnM1=7.06835)", 9*math.pi/4, 7.068351), ("59/8*ln(phi) (vs c=3.54876)", (59/8)*math.log(PHI_GOLD), 3.548755), ("|cd| (63/8*lnB=18.2044)", (63/8)*math.log(LAM38_P6/C25_REF), 18.198)]:
        hits = sorted([(abs((round((tv/bv)*q)/q)*bv/tv-1)*100, f"{round((tv/bv)*q)}/{q}*{bnm}", ((round((tv/bv)*q)/q)*bv/tv-1)*100)
                       for bnm, bv in basis.items() for q in range(1,13) if round((tv/bv)*q)>0 and math.gcd(round((tv/bv)*q),q)==1 and abs((round((tv/bv)*q)/q)*bv/tv-1)*100<0.06])
        n_lee = sum(1 for x in rng.uniform(0.5*tv, 1.5*tv, 2000) if any(round((x/bv)*q)>0 and abs((round((x/bv)*q)/q)*bv/x-1)<1e-4 for bv in basis.values() for q in range(1,13)))
        print(f"  {nm:28s}: diff_emp={(tv/emp-1)*100:+.4f}% | LEE(q<=12,0.01%)={n_lee/20:.1f}% | hits<0.06%: " + (", ".join(f"{e}({r:+.4f}%)" for _,e,r in hits[:4]) or "none"))

def main():
    t0 = time.time(); d8, R8 = nl.d8, nl.d8['R_ARR']
    idx_DC = np.array([[nl.INDEX[r] for p in Pcp for r in d8['DCc'][c] if d8['places'][r] == p] for c in range(3)], int)
    brk_mean, ts, B0s, Msss = part1_su3_check(d8, R8, idx_DC)
    lams, alphas = part2_c25_scan(d8, R8, idx_DC, brk_mean, ts, B0s, Msss)
    part3_invariant_audit(lams, alphas)
    print(f"\nElapsed: {time.time() - t0:.2f}s")

if __name__ == '__main__':
    main()
