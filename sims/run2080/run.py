import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS',
           'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys, math, time, warnings
sys.dont_write_bytecode = True
import numpy as np, scipy.linalg as la
from scipy.optimize import least_squares
warnings.filterwarnings('ignore')

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path: sys.path.insert(0, ROOT)
import sims.neu_lib as nl
from physics import e8
from sims.run2054.run import P0, Pc, Pcp, CROSS, P10_ORD, H_UP_ALL, H_DN_ALL, B_RAW, mod_wt, neu_solve_from_basis, build_tensors_c0, eval_from_mats
from sims.run2057.run import NUFIT24, SIGMA17_PDG, get_sm_3L_Mt, _make_tier1_ctx
from sims.run2058.run import PHI_GOLD
from sims.run2059.run import LAM38_P6
from sims.run2065.run import SEED_5P, eval_custom_sectors, induced_schur_phases

def main():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt16, _ = get_sm_3L_Mt(1e16, True)
    M2, xiu, c25, au_pi, ad_pi = SEED_5P; al_pi = -au_pi - ad_pi
    M1, B = (PHI_GOLD**2)*(M2**2), LAM38_P6/c25
    U10, Unu, r21, _ = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
    v0, v8 = U10[:, 0], U10[:, 8]; vd = (v0 + (-1.0/M1)*v8); vd /= la.norm(vd)
    U5, D5, L5 = np.tensordot(np.conj(v0),ts['TU'],(0,0)), np.tensordot(vd,ts['TD'],(0,0)), np.tensordot(v0,ts['TL'],(0,0))
    Us, Ds, Ls = U5[:3,3:5]@la.inv(U5[3:5,3:5])@U5[3:5,:3], D5[:3,3:]@la.pinv(D5[3:,3:])@D5[3:,:3], L5[:3,3:]@la.pinv(L5[3:,3:])@L5[3:,:3]
    s10, sdc = np.array([1.0/M1, 1.0/M2, 1.0]), np.array([c25, 1.0/B, B])

    print("=== PART 1: INTRINSIC PHASES IN U5, D5, L5 (BEFORE e^{i a_f}) ===")
    for nm, M3, Ms, sl, sr, ap in [('U',U5[:3,:3],Us,s10,s10,au_pi), ('D',D5[:3,:3],Ds,s10,sdc,ad_pi), ('L',L5[:3,:3],Ls,s10,np.ones(3),al_pi)]:
        Mc3, Mcs = (sl[:,None]*sr[None,:])*M3, (sl[:,None]*sr[None,:])*Ms
        r0, ra = np.angle(np.trace(M3.conj().T@Ms))/math.pi, np.angle(np.trace(M3.conj().T@(np.exp(1j*ap*math.pi)*Ms)))/math.pi
        s0, sa = np.angle(np.trace(Mc3.conj().T@Mcs))/math.pi, np.angle(np.trace(Mc3.conj().T@(np.exp(1j*ap*math.pi)*Mcs)))/math.pi
        diag = [round(float(np.angle(M3[i,i]/Ms[i,i])/math.pi), 4) if abs(M3[i,i])>1e-12 else None for i in range(3)]
        offd = {(i,j): round(float(np.angle(M3[i,j]/Ms[i,j])/math.pi), 4) for i in range(3) for j in range(3) if i!=j and abs(M3[i,j])>1e-12 and abs(Ms[i,j])>1e-12}
        print(f"{nm}: raw argTr/pi={r0:+.5f}->{ra:+.5f} | scaled argTr/pi={s0:+.5f}->{sa:+.5f}\n   diag={diag} | offdiag={offd}\n   arg det(M3,Ms)/pi=({np.angle(la.det(M3))/math.pi:+.5f},{np.angle(la.det(Ms))/math.pi:+.5f})")
    for tag, (au, ad, al) in [('a=0', (0,0,0)), ('5pA', (au_pi*math.pi, ad_pi*math.pi, al_pi*math.pi))]:
        Uc, Dc, Lc = (s10[:,None]*s10[None,:])*(U5[:3,:3]-xiu*np.exp(1j*au)*Us), (s10[:,None]*sdc[None,:])*(D5[:3,:3]-np.exp(1j*ad)*Ds), s10[:,None]*(L5[:3,:3]-np.exp(1j*al)*Ls)
        ev = eval_custom_sectors(U5, D5, L5, Unu, r21, M2, xiu, c25, tgt16, (au, ad, al))
        print(f"[{tag}] chi2={ev[0]:.3f}, max17={ev[1]:.4f}, dCKM={ev[4]:.2f}, J={ev[3][11]:.3e}, arg det(Uc,Dc,Lc)/pi=({np.angle(la.det(Uc))/math.pi:+.4f},{np.angle(la.det(Dc))/math.pi:+.4f},{np.angle(la.det(Lc))/math.pi:+.4f})")

    print("\n=== PART 2a: GENUINE COMPLEX PROPAGATOR & H_f / v_0 ABLATIONS ===")
    Hu, Hd, Hl = (B_RAW['25']-(1/3)*B_RAW['18']).conj(), (B_RAW['38']+0.125*B_RAW['25']).conj(), B_RAW['25'].conj()
    ts_r = build_tensors_c0(Hu.real.astype(complex), Hd.real.astype(complex), Hl.real.astype(complex))
    for lbl, rH, rv, r3H in [('full_complex',0,0,0), ('real_Hf_all',1,0,0), ('real_v0_all',0,1,0), ('real_Hf_3H_H3',0,0,1)]:
        ts_, v0_, vd_ = (ts_r if rH else ts), (np.abs(v0).astype(complex) if rv else v0), (np.abs(vd).astype(complex) if rv else vd)
        u5, d5, l5 = np.tensordot(np.conj(v0_),ts_['TU'],(0,0)), np.tensordot(vd_,ts_['TD'],(0,0)), np.tensordot(v0_,ts_['TL'],(0,0))
        if r3H:
            u5r, d5r, l5r = np.tensordot(np.conj(v0_),ts_r['TU'],(0,0)), np.tensordot(vd_,ts_r['TD'],(0,0)), np.tensordot(v0_,ts_r['TL'],(0,0))
            u5[:3,3:], u5[3:,:3] = u5r[:3,3:], u5r[3:,:3]; d5[:3,3:], d5[3:,:3] = d5r[:3,3:], d5r[3:,:3]; l5[:3,3:], l5[3:,:3] = l5r[:3,3:], l5r[3:,:3]
        us_, ds_, ls_ = u5[:3,3:5]@la.inv(u5[3:5,3:5])@u5[3:5,:3], d5[:3,3:]@la.pinv(d5[3:,3:])@d5[3:,:3], l5[:3,3:]@la.pinv(l5[3:,3:])@l5[3:,:3]
        ev0, ev5 = eval_custom_sectors(u5,d5,l5,Unu,r21,M2,xiu,c25,tgt16,(0,0,0)), eval_custom_sectors(u5,d5,l5,Unu,r21,M2,xiu,c25,tgt16,(au_pi*math.pi,ad_pi*math.pi,al_pi*math.pi))
        print(f"  {lbl:14s}: argTr/pi=({np.angle(np.trace(u5[:3,:3].conj().T@us_))/math.pi:+.4f},{np.angle(np.trace(d5[:3,:3].conj().T@ds_))/math.pi:+.4f},{np.angle(np.trace(l5[:3,:3].conj().T@ls_))/math.pi:+.4f}) | chi2(0)={ev0[0]:.1f}, chi2(5pA)={ev5[0]:.1f}")
    DsT, LsT = D5[:3,3:]@D5[3:,3:].T@la.inv(D5[3:,3:]@D5[3:,3:].T)@D5[3:,:3], L5[:3,3:]@L5[3:,3:].T@la.inv(L5[3:,3:]@L5[3:,3:].T)@L5[3:,:3]
    _, _, prT, dckT, _ = eval_from_mats((s10[:,None]*s10[None,:])*(U5[:3,:3]-xiu*Us), (s10[:,None]*sdc[None,:])*(D5[:3,:3]-DsT), s10[:,None]*(L5[:3,:3]-LsT), Unu, r21, tgt16, math.pi)
    c2T = float(np.sum(np.append(np.log(np.maximum(prT/tgt16,1e-12))/SIGMA17_PDG[:16], math.log(dckT/NUFIT24['d_ckm'])/SIGMA17_PDG[16])**2))
    print(f"  nonconj_MT_inv: argTr_DL/pi=({np.angle(np.trace(D5[:3,:3].conj().T@DsT))/math.pi:+.4f},{np.angle(np.trace(L5[:3,:3].conj().T@LsT))/math.pi:+.4f}) | chi2(a_u=0)={c2T:.1f} -> FAIL")

    print("\n=== PART 2b: v_0 ORBIT PHASES ON {P_cp, CROSS, P_0} (Y = a+b+h) ===")
    idx_cp, idx_cr = [nl.PIDX[p] for p in Pcp], [nl.PIDX[p] for p in CROSS]
    def ev_orb(p):
        def pv(v): w = v.copy(); w[idx_cp]*=np.exp(1j*p[0]); w[idx_cr]*=np.exp(1j*p[1]); return w
        return eval_custom_sectors(np.tensordot(np.conj(pv(v0)),ts['TU'],(0,0)), np.tensordot(pv(vd),ts['TD'],(0,0)), np.tensordot(pv(v0),ts['TL'],(0,0)), Unu, r21, M2, xiu, c25, tgt16)
    g_orb = min(((ev_orb([a,b])[0],[a,b]) for a in np.linspace(-math.pi,math.pi,9,False) for b in np.linspace(-math.pi,math.pi,9,False)), key=lambda x:x[0])
    o_orb = least_squares(lambda p: ev_orb(p)[2], g_orb[1], bounds=([-2*math.pi]*2,[2*math.pi]*2), max_nfev=80); r_orb = ev_orb(o_orb.x)
    print(f"  U h=(Pcp,CROSS,CROSS,P0); D,L h=(P0,CROSS[3..8]+0[9],CROSS,Pcp) => a_d==a_l==-a_u\n  2p fit (phi_cp,phi_X)/pi=({o_orb.x[0]/math.pi:+.4f},{o_orb.x[1]/math.pi:+.4f}): chi2={r_orb[0]:.2f}, max17={r_orb[1]:.4f}, ind_sch={induced_schur_phases(*r_orb[6])} -> FAIL")

    print("\n=== PART 2c: SU(5) -> 3 + 2 HYPERCHARGE / COLOUR-WEAK HOLONOMY ===")
    for nm, w in [('SU5_5=3+2_(-1,+3/5,+2/5)',(-1.0,0.6,0.4)), ('SU5_naive_(-2,+1,+1)',(-2.0,1.0,1.0)), ('SM_Y_R_(-2/3,+1/3,-1/2)',(-2/3,1/3,-0.5)), ('SM_Qem_(+2/3,-1/3,-1)',(2/3,-1/3,-1.0))]:
        b1 = min(((eval_custom_sectors(U5,D5,L5,Unu,r21,M2,xiu,c25,tgt16,(w[0]*t,w[1]*t,w[2]*t))[0], t) for t in np.linspace(-2*math.pi,2*math.pi,49)), key=lambda x:x[0])
        o1 = least_squares(lambda p: eval_custom_sectors(U5,D5,L5,Unu,r21,M2,xiu,c25,tgt16,(w[0]*p[0],w[1]*p[0],w[2]*p[0]))[2], [b1[1]], bounds=([-4*math.pi],[4*math.pi]), max_nfev=60)
        e1 = eval_custom_sectors(U5,D5,L5,Unu,r21,M2,xiu,c25,tgt16,(w[0]*o1.x[0],w[1]*o1.x[0],w[2]*o1.x[0]))
        def rv4(p):
            rn_ = neu_solve_from_basis(B0s, Msss, {'38':1.0,'25':p[2]})
            if rn_ is None: return np.ones(17)*50.0
            u10_, unu_, r21_, _ = rn_; v0_, v8_ = u10_[:,0], u10_[:,8]; vd_ = v0_+(-1.0/((PHI_GOLD**2)*(p[0]**2)))*v8_; vd_/=la.norm(vd_)
            out = eval_custom_sectors(np.tensordot(np.conj(v0_),ts['TU'],(0,0)), np.tensordot(vd_,ts['TD'],(0,0)), np.tensordot(v0_,ts['TL'],(0,0)), unu_, r21_, p[0], p[1], p[2], tgt16, (w[0]*p[3],w[1]*p[3],w[2]*p[3]))
            return out[2] if out else np.ones(17)*50.0
        o4 = least_squares(rv4, [M2,xiu,c25,o1.x[0]], bounds=([10,4,0.2,-4*math.pi],[40,30,0.9,4*math.pi]), max_nfev=100)
        print(f"  {nm:26s}: chi2_1p={e1[0]:9.2f} (max17={e1[1]:.4f}), chi2_4p={float(np.sum(rv4(o4.x)**2)):8.2f}, th/pi={o4.x[3]/math.pi:+.4f}, a/pi={[round(float(x*o4.x[3]/math.pi),4) for x in w]}")

    print("\n=== PART 2d: E_8 COXETER TICK W EIGENPHASES (2pi/2, 2pi/3, 2pi/5) ===")
    d8 = nl.d8; W, C8 = d8['W'], d8['C8']; evW, VW = la.eig(W); Vinv = la.inv(VW); Wint = np.round(W).astype(int); tick_of = {}
    for r in nl.R_LIST:
        if r not in tick_of:
            cur = r
            for t in range(30): tick_of[cur] = t; cur = tuple((Wint @ np.array(cur, int)).tolist())
    qu5, uc5, qd5, dc10, ec5, lm10 = nl.get_pl(d8['QUc'][0],Pc+list(P0)), nl.get_pl(d8['UCc'][0],Pc+list(P0)), nl.get_pl(d8['QDc'][0],Pc+list(P0)), nl.get_pl(d8['DCc'][0],P10_ORD), nl.get_pl(d8['EC'],Pc+list(P0)), nl.get_pl(d8['LM'],P10_ORD)
    m4X = [r for r in nl.S20_L if d8['places'][r] == ('4', 'X')]
    for nm, rs in [('QU',qu5),('UC',uc5),('QD',qd5),('DC',dc10),('EC',ec5),('LM',lm10),('m4X',m4X)]:
        wts = {}
        for r in rs:
            c = Vinv @ np.array(r, float)
            for k in range(8): a = round(abs(np.angle(evW[k]))/math.pi, 4); wts[a] = wts.get(a, 0.0) + abs(c[k])**2/len(rs)
        print(f"  W-spec {nm:3s}: " + ", ".join(f"{k}pi:{v:.3f}" for k, v in sorted(wts.items())))
    def ext(Hm, rows, cols, Hs, cal=None, ru=None, is_lep=False):
        return [(nl.PIDX[nl.P_LB0[e8.neg(nl.add(a,b))]] if e8.neg(nl.add(a,b)) in nl.P_LB0 else nl.PIDX[nl.P_L0[e8.neg(nl.add(a,b))]], i, j,
                 (nl.eps(nl.W_TICK,ru[i]) if ru is not None else 1)*(nl.eps(nl.W_ROOT,cal[j]) if cal is not None else 1)*nl.eps(a,b)*nl.sgm(e8.neg(nl.add(a,b)))*Hm[nl.INDEX[a],nl.INDEX[b]]*nl.SQRT[nl.mir_of(b,'max_place')]*mod_wt('N_sym',nl.INDEX[b] if is_lep else nl.INDEX[a],nl.INDEX[a] if is_lep else nl.INDEX[b]), a, b, e8.neg(nl.add(a,b)))
                for i, a in enumerate(rows) for j, b in enumerate(cols) if nl.INNER[nl.INDEX[a], nl.INDEX[b]] == -1 and e8.neg(nl.add(a, b)) in Hs]
    eU, eD, eL = ext(Hu,qu5,uc5,H_UP_ALL), ext(Hd,qd5,dc10,H_DN_ALL,None,qu5), ext(Hl,ec5,lm10,H_DN_ALL,[nl.L0[p] for p in P10_ORD],None,True)
    P25 = sum(np.outer(VW[:,k], Vinv[k,:]) for k,z in enumerate(evW) if abs(abs(np.angle(z))-2*math.pi/5)<1e-4)
    for nm, fn in [('tick_h_mod30', lambda a,b,h: tick_of[h]/30.0), ('W_2pi5_h', lambda a,b,h: float((np.array(h)@C8@P25@np.array(h)).real))]:
        def ev_w(th):
            TU, TD, TL = np.zeros((10,5,5),complex), np.zeros((10,5,10),complex), np.zeros((10,5,10),complex)
            for pk,i,j,val,a,b,h in eU: TU[pk,i,j] += val*np.exp(1j*th*fn(a,b,h))
            for pk,i,j,val,a,b,h in eD: TD[pk,i,j] += val*np.exp(1j*th*fn(a,b,h))
            for pk,i,j,val,a,b,h in eL: TL[pk,i,j] += val*np.exp(1j*th*fn(a,b,h))
            return eval_custom_sectors(np.tensordot(np.conj(v0),TU,(0,0)), np.tensordot(vd,TD,(0,0)), np.tensordot(v0,TL,(0,0)), Unu, r21, M2, xiu, c25, tgt16)
        b1 = min(((ev_w(t)[0], t) for t in np.linspace(-2*math.pi, 2*math.pi, 25)), key=lambda x:x[0])
        o1 = least_squares(lambda p: ev_w(p[0])[2], [b1[1]], bounds=([-4*math.pi],[4*math.pi]), max_nfev=50); e1 = ev_w(o1.x[0])
        print(f"  {nm:14s}: chi2_1p={e1[0]:9.2f}, th/pi={o1.x[0]/math.pi:+.4f}, ind_sch={induced_schur_phases(*e1[6])} -> FAIL")
    print(f"\nElapsed: {time.time() - t0:.2f}s")

if __name__ == '__main__':
    main()
