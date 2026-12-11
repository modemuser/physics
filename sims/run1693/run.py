import sys; sys.path.insert(0,'<local-path>')
from lib93 import *
from sect import *
import json
rng=np.random.default_rng(1693)
R={}
def real(Mc): return np.block([[Mc.real,-Mc.imag],[Mc.imag,Mc.real]])
LR=[real(1j*g) for g in G5]                      # Cl(0,5) on R^8 (= C^4 realified)
Li=[sum(v*LR[A] for A,v in enumerate(np.r_[s[i],1/np.sqrt(5)])) for i in range(5)]
def tick_gen(Af,n,u,mode='T2'):
    w=np.concatenate([u,u])/np.sqrt(2); S=2*np.outer(w,w.conj())-np.eye(2*n); Rev=np.kron(np.array([[0,1],[1,0]]),np.eye(n))
    def U(k):
        k=np.asarray(k,float); A=Af(k); B=Af(-k).conj().T if mode=='T2' else A.conj().T
        Z0=np.zeros((n,n)); return Rev@np.block([[A,Z0],[Z0,B]])@S
    return U,S
al=1/np.sqrt(5)
def C2R(alpha):
    def A(k):
        M=np.eye(8)
        for i in range(5): M=expm(-alpha*(s[i]@k)*Li[i])@M
        return M
    return A
def Wax(lam):
    def A(k):
        M=np.eye(8)
        for a in range(4): M=expm(-lam*k[a]*LR[a])@M
        return M
    return A
def C2c(alpha):
    def A(k):
        M=np.eye(4,dtype=complex)
        for i in range(5): M=expm(1j*alpha*(s[i]@k)*Gam[i])@M
        return M
    return A
def short(r): return {k:(round(v,4) if isinstance(v,float) else v) for k,v in r.items() if k!='speed_mean_sorted'}
def ana(U,S,n,label=''):
    ks=[rng.uniform(-1.2,1.2,4) for _ in range(5)]
    r={}
    r['unitary']=float(max(np.abs(U(k).conj().T@U(k)-np.eye(2*n)).max() for k in ks))
    r['T2_err']=float(max(np.abs(S@U(-k)@S@U(k)-np.eye(2*n)).max() for k in ks))
    r['pair_vs_net_err']=float(max(max(min(abs(np.linalg.eigvals(U(k))-np.exp(1j*sg*omnet(k*al*np.sqrt(5) if False else k)))) for sg in(1,-1)) for k in ks))
    r['even_err']=float(max(mind(ph(U(k)),ph(U(-k))) for k in ks))
    sp=speeds(U,D4)
    r['n_states']=2*n; r['n_flat(speed<0.02)']=int((sp[0]<0.02).sum()); r['n_moving']=int((sp[0]>=0.02).sum())
    mv=[row[row>=0.02] for row in sp]
    r['speed_values']=np.unique(np.round(np.concatenate(mv),3)).tolist()
    return r
# ---------- 0. control: the plain net (mirror backward block) ----------
Dn=lambda k: np.diag(np.exp(1j*(s@k)))
U0,_=build_tick(Dn,1,'mirror'); R['N0_net']=short(analyse(U0,1,rng))
# ---------- A: permutation turn Q cycling the four axes ----------
# 4-cycle sigma of links 0->1->2->3->0, link 4 fixed
perm=[1,2,3,0,4]; Q=np.zeros((5,5)); 
for i,j in enumerate(perm): Q[j,i]=1      # Q e_i = e_{perm(i)}
sproj=s.T                                   # 4x5 : columns = link vectors
# Q acts on R^4 (standard rep): Rm with Rm s_i = s_perm(i)
Rm=(s.T@Q.T@s).T                            # maps s_i-> s_perm(i)
# eigen-decomposition of Rm to find a cyclic frame
w_,V_=np.linalg.eig(Rm); R['A_eigs_of_4cycle_on_R4']=np.round(np.sort_complex(w_),4).astype(str).tolist()
# frame e_a = Rm^(a) e_1 orthonormal: choose e_1 = (1/2) sum of unit eigenvectors, real: use projection onto eigenspaces
P=[]; 
for lam in (1,-1):
    v=np.linalg.svd(Rm-lam*np.eye(4))[2][-1]; P.append(v)
vi=np.linalg.svd(Rm-1j*np.eye(4))[2][-1].conj() if False else None
# build e1 via circulant requirement numerically: e1 = (a0+ a1 + a2)/..., simply solve: find e1 with Gram(e1,Rm e1,Rm^2 e1,Rm^3 e1)=I
from scipy.optimize import least_squares
def gram_res(x):
    F=np.array([np.linalg.matrix_power(Rm,a)@x for a in range(4)]); G=F@F.T-np.eye(4); return G[np.triu_indices(4)]
best=None
for t in range(30):
    r=least_squares(gram_res,rng.normal(size=4))
    if best is None or r.cost<best.cost: best=r
e1=best.x; F=np.array([np.linalg.matrix_power(Rm,a)@e1 for a in range(4)])     # rows = frame axes e_a
R['A_frame_orthonormal_residual']=float(np.abs(F@F.T-np.eye(4)).max())
sc=s@F.T                                    # coordinates of links in the cyclic frame: sc[i,a]=e_a.s_i
# check Q D_a Q^-1 = D_{a+1}: diag entries sc[:,a] permuted
ok=all(np.allclose(Q@np.diag(sc[:,a])@Q.T,np.diag(sc[:,(a+1)%4])) for a in range(4))
R['A_Q_cycles_the_four_diagonal_moves']=bool(ok)
def A_perm(k):  # four quarter-steps: move all links along axis a then Q
    M=np.eye(5,dtype=complex)
    for a in range(4): M=Q@np.diag(np.exp(1j*k[a]*sc[:,a]))@M
    return M
R['A_Q^4_is_identity']=bool(np.allclose(np.linalg.matrix_power(Q,4),np.eye(5)))
# monomial?: A is permutation x diagonal; compare to net at the frame momentum
kk=rng.uniform(-1,1,4); Ak=A_perm(kk)
R['A_is_diagonal_in_link_basis']=bool(np.abs(Ak-np.diag(np.diag(Ak))).max()<1e-12)
# build ticks (T1/mirror modes: D diag) and compare spectra with net at momentum k'=F^T k
UA,_=build_tick(lambda k:A_perm(k),1,'mirror'); 
kp=F.T@kk; R['A_spectrum_equals_net_at_rotated_k']=float(mind(ph(UA(kk)),ph(U0(kp))))
R['A_analysis_mirror_mode']=short(analyse(UA,1,rng))
# ---------- dimension facts ----------
R['dim_argument']="a real complex structure (L^2=-1) needs even real dimension: none on R^5; q anticommuting ones on R^n need n multiple of 4 (q=3), 8 (q=4,5): Cl(0,3)=H+H (R^4), Cl(0,4)=M2(H) (R^8), Cl(0,5)=M4(C) (R^8); complex Hermitian version: q=4,5 gammas need C^4"
# ---------- E5: so(5) boosts on R^5 = u + 4 ----------
lam=1/np.sqrt(5)
def E5(k):
    M=np.eye(5)
    for a in range(4): M=expm(lam*k[a]*(BM@Mvec(4,a)@BM.T))@M
    return M.astype(complex)
UE,_=build_tick(E5,1,'T2'); rE=analyse(UE,1,rng)
# order of the slow bands: eigenphase scaling
def slow_scaling(U,ksz):
    out=[]
    for k0 in ksz:
        p=ph(U(np.array([0,0,k0,0.]))); q=np.minimum(np.abs(p),np.pi-np.abs(p)); out.append(np.sort(q)[::-1][:10])
    return out
sc1=slow_scaling(UE,[1e-2,2e-2]); 
R['E5_so5_boosts']=dict(short(rE),slow_band_ratio_k_2k=np.round(np.sort(sc1[1])/np.maximum(np.sort(sc1[0]),1e-30),2).tolist())
# ---------- B, C, D (link-index candidates with spinor) ----------
def AB(k):
    M=np.eye(4,dtype=complex)
    for a in range(4): M=expm(1j*0.5*k[a]*G5[a])@M
    return np.kron(np.eye(5),M)
def AC(k):
    out=np.zeros((20,20),complex)
    for i in range(5):
        Pp=np.zeros((5,5)); Pp[i,i]=1; out+=np.kron(Pp,expm(1j*(s[i]@k)*Gam[i]))
    return out
R['B_spinor_only_T2']=short(analyse(build_tick(AB,4,'T2')[0],4,rng))
R['C_gamma_diag_T2']=short(analyse(build_tick(AC,4,'T2')[0],4,rng))
R['C_gamma_diag_T1']=short(analyse(build_tick(AC,4,'T1')[0],4,rng))
# C T1 isospectral with 4 copies of the net?
UC,_=build_tick(AC,4,'T1'); kk=rng.uniform(-1,1,4)
pn=ph(U0(kk)); R['C_T1_spectrum_vs_4_net_copies']=float(mind(ph(UC(kk)),np.tile(pn,4)))
# ---------- C2: Gamma-ordered product on the spinor, complex 4 ----------
u4=np.array([1,0,0,0],complex)
UC2,SC2=tick_gen(C2c(al),4,u4,'T2'); R['C2_complex_spinor_T2']=short(ana(UC2,SC2,4))
# ---------- C2R: real, 8 per orientation, links ----------
UR,SR=tick_gen(C2R(al),8,np.eye(8)[0],'T2'); R['C2R_links_T2_u=chir+']=short(ana(UR,SR,8))
# ---------- W: Clifford on the four axes ----------
UW,SW=tick_gen(Wax(0.5),8,np.eye(8)[0],'T2'); R['W_axes_T2_u=e1']=short(ana(UW,SW,8))
# exact spectral laws
Ks=[rng.uniform(-1.5,1.5,4) for _ in range(6)]
def law_test(Af,cosfun,n=8):
    m=0
    for k in Ks:
        P_=Af(-k).T@Af(k); e=np.angle(np.linalg.eigvals(P_))/2
        th=np.arccos(cosfun(k))/2
        m=max(m,max(min(abs(np.exp(1j*x)-np.exp(1j*th)),abs(np.exp(1j*x)-np.exp(-1j*th))) for x in e))
    return float(m)
R['law_C2R_cos2theta=prod_i cos(2 alpha k.s_i)']=law_test(C2R(al),lambda k:np.prod(np.cos(2*al*(s@k))))
R['law_W_cos2theta=prod_a cos(2 lam k_a)']=law_test(Wax(0.5),lambda k:np.prod(np.cos(k)))
# spectrum structure and multiplicities at a random k
k=np.array([0.31,-0.22,0.4,0.17])
for name,(U_,S_),cth in (('C2R',(UR,SR),lambda k:np.arccos(np.prod(np.cos(2*al*(s@k))))/2),('W',(UW,SW),lambda k:np.arccos(np.prod(np.cos(k)))/2)):
    p=np.sort(ph(U_(k))); th=cth(k)
    cnt=dict(flat0=int((abs(p)<1e-9).sum()),flatpi=int((abs(abs(p)-np.pi)<1e-9).sum()),
             plus_theta=int((abs(p-th)<1e-9).sum()),minus_theta=int((abs(p+th)<1e-9).sum()),
             plus_pi_minus_theta=int((abs(p-(np.pi-th))<1e-9).sum()),minus_pi_minus_theta=int((abs(p+(np.pi-th))<1e-9).sum()))
    rest=[round(float(x),5) for x in p if min(abs(x),abs(abs(x)-np.pi),abs(x-th),abs(x+th),abs(x-(np.pi-th)),abs(x+(np.pi-th)))>1e-9]
    R['multiplicities_%s'%name]=dict(cnt,other_phases=rest,theta=round(float(th),5))
# W: pair exact iff chirality 0
Om=LR[0]@LR[1]@LR[2]@LR[3]
wv,Vv=np.linalg.eigh(Om); Pp_=Vv[:,wv>0]; Qq_=Vv[:,wv<0]
def uchi(chi):
    a=rng.normal(size=4); a/=np.linalg.norm(a); b=rng.normal(size=4); b/=np.linalg.norm(b)
    return np.sqrt((1+chi)/2)*(Pp_@a)+np.sqrt((1-chi)/2)*(Qq_@b)
def pair_err_W(u):
    U_,S_=tick_gen(Wax(0.5),8,u/np.linalg.norm(u),'T2'); e=0
    for k in Ks:
        t=np.arccos(np.prod(np.cos(k/2))); p=ph(U_(k)); e=max(e,min(abs(np.exp(1j*p)-np.exp(1j*t))))
    return e
R['W_pair_vs_chirality']={('chi=%.1f'%c):[float('%.2e'%pair_err_W(uchi(c))) for _ in range(3)] for c in (1,0.5,0,-0.5,-1)}
R['W_pair_error_generic_u']=float('%.2e'%pair_err_W(rng.normal(size=8)))
# W: structure of the 8: u, L_a u, and the bivector images
u=uchi(0.0); Ls=LR[:4]
five=np.array([u]+[L@u for L in Ls]).T; R['W_u,L_a u orthonormal']=bool(np.allclose(five.T@five,np.eye(5)))
biv=np.array([Ls[a]@Ls[b]@u for a in range(4) for b in range(a+1,4)]).T
R['W_rank_of_bivector_images_L_aL_b_u']=int(np.linalg.matrix_rank(biv,tol=1e-9))
R['W_rank_of_all (u, L_a u, L_aL_b u)']=int(np.linalg.matrix_rank(np.hstack([five,biv]),tol=1e-9))
# C2R: pair vs any u (search) -- see t18 (0.0108 best); here the two chirality classes
def pair_err_C2R(u):
    U_,S_=tick_gen(C2R(al),8,u/np.linalg.norm(u),'T2'); e=0
    for k in Ks:
        t=omnet(k); p=ph(U_(k)); e=max(e,min(abs(np.exp(1j*p)-np.exp(1j*t))))
    return e
R['C2R_pair_vs_net_err_e1,e2']=[float('%.2e'%pair_err_C2R(np.eye(8)[0])),float('%.2e'%pair_err_C2R(np.eye(8)[1]))]
# identity omega_s(k)=2 theta(k/2) for W (exact) and for C2R (not)
def pair_phase(Af,u,k,tgt):
    U_,S_=tick_gen(Af,8,u,'T2'); p=ph(U_(k)); p=p[(p>0)&(p<np.pi)]; return p
m=0
for k in Ks:
    Uk,_=tick_gen(Wax(0.5),8,uchi(0.0),'T2'); p=ph(Uk(k)); th2=2*np.arccos(np.prod(np.cos(k/2)*0+np.cos(k/2)))/2*0
    # 2 theta(k/2): cos(2 theta(k/2)) = prod cos(2 lam k_a/2) = prod cos(k_a/2)
    om=np.arccos(np.prod(np.cos(k/2))); m=max(m,min(abs(np.exp(1j*p)-np.exp(1j*om))))
R['W_pair_omega_s(k)=2theta(k/2)_err']=float(m)
# ---------- spin / helicity content for the 3D observer (first-order generators at k=0) ----------
for name,Ux in (('C2R',UR),('W',UW),('C2_complex',UC2)):
    R['sectors_%s'%name]=[dict(eps=float(sec['eps'].real) if hasattr(sec['eps'],'real') else sec['eps'],dim=sec['dim'],hel=helicity_table(sec)) for sec in sectors(Ux)]
# ---------- hidden momentum k4: dispersion along (0,0,kz,k4) ----------
rows=[]
for kz,k4 in [(0.1,0),(0,0.1),(0.07,0.07),(0.2,0),(0,0.2),(0.1,0.2),(0.4,0.4)]:
    kvec=np.array([0,0,kz,k4])
    for name,(Ux,cth) in (('C2R',(UR,lambda k:np.arccos(np.prod(np.cos(2*al*(s@k))))/2)),('W',(UW,lambda k:np.arccos(np.prod(np.cos(k)))/2))):
        th=cth(kvec); rows.append(dict(tick=name,kz=kz,k4=k4,theta=round(float(th),6),theta_over_c_norm=round(float(th/np.hypot(kz,k4)/(al if name=='C2R' else 0.5)),5)))
R['hidden_momentum_theta_vs_|k|']=rows
# massless/massive reading: theta(0,0,kz,k4)^2 ~ c^2(kz^2+k4^2): mass = c|k4| for ALL moving bands (they share theta)
# ---------- relation to E12: V* ----------
# V*: real 4x4 left turns
def qmul(p,q):
    a0,a1,a2,a3=p; b0,b1,b2,b3=q
    return np.array([a0*b0-a1*b1-a2*b2-a3*b3,a0*b1+a1*b0+a2*b3-a3*b2,a0*b2-a1*b3+a2*b0+a3*b1,a0*b3+a1*b2-a2*b1+a3*b0])
E4=np.eye(4); L3=[np.array([qmul(E4[:,a+1],E4[:,j]) for j in range(4)]).T for a in range(3)]
def Astar(k):
    M=np.eye(4)
    for a in range(3): M=expm(-0.5*k[a]*L3[a])@M
    return M
uV=np.ones(4)/2
UV,SV=tick_gen(Astar,4,uV,'T2')
k3=np.array([0.31,-0.22,0.4])
pV=np.sort(ph(UV(k3)))
# W at k4=0 with u in an eigenspace of Omega3=L1L2L3
Om3=LR[0]@LR[1]@LR[2]; w3,V3=np.linalg.eigh(Om3)
uE=V3[:,w3>0][:,0]
UWr,_=tick_gen(Wax(0.5),8,uE,'T2'); pW=np.sort(ph(UWr(np.r_[k3,0.0])))
R['E12_Vstar_phases']=np.round(pV,5).tolist(); R['E13_W_k4=0_u in Omega3=+1_phases']=np.round(pW,5).tolist()
R['E12_W(k4=0) contains V* spectrum (max dist of V* phases to W phases)']=float(mind(pV,pW))
# C2R at k4=0
UR3,_=tick_gen(C2R(al),8,np.eye(8)[0],'T2'); pR=np.sort(ph(UR3(np.r_[k3,0.0])))
th3=np.arccos(np.prod(np.cos(2*al*(s@np.r_[k3,0.0]))))/2
thV=np.arccos(np.prod(np.cos(k3)))/2
R['C2R_k4=0: theta (links form), V*: theta (axes form)']=[round(float(th3),5),round(float(thV),5)]
R['C2R_k4=0_matches_V*_by_rescaling_k?']="theta_C2R(k)^2~ al^2|k|^2 (speed al), V* speed 1/2; forms prod_i cos(2 al k.s_i) over four tetra links against prod_a cos k_a differ at k^4"
k3b=np.array([0.5,0.5,0.5,0]); R['k4=0 check at (.5,.5,.5): prod_i<=4 cos(k.eps_i/2) vs cos kx cos ky cos kz (alpha=1/2, links form vs axes form)']=[float(np.prod([np.cos(np.array(e)@k3b[:3]/2) for e in eps])),float(np.prod(np.cos(k3b[:3])))]
json.dump(R,open('<local-path>','w'),indent=1,default=str)
for k_,v in R.items(): print(k_,':',json.dumps(v,default=str)[:700])
# ---- extra: E5 slow bands: exponent
def qband(U,k0):
    p=ph(U(np.array([0,0,k0,0.]))); q=np.minimum(np.abs(p),np.pi-np.abs(p)); return np.sort(q)
q1=qband(UE,1e-2); q2=qband(UE,2e-2)
R['E5_sorted_|phase| at k=0.01 and 0.02 (distance to 0/pi)']=[np.round(q1,6).tolist(),np.round(q2,6).tolist()]
# moving pair of E5: omega vs net law
# ---- commutant dims
def commutant_dim(H):
    n=H[0].shape[0]; I=np.eye(n)
    M=np.vstack([np.kron(h.T,I)-np.kron(I,h) for h in H]); sv=np.linalg.svd(M,compute_uv=False); return int((sv<1e-8).sum())
R['commutant_dims_of_first_order_G_C2R']=[(float(sec['eps'].real),sec['dim'],commutant_dim(sec['H'])) for sec in sectors(UR)]
# sector -1 as so(4) rep: Casimirs of su(2)_L, su(2)_R from the six covariant rotations
def so4_content(Ux):
    sec=[x for x in sectors(Ux) if x['eps'].real<0][0]; cr=rot_generators(sec)
    J={k:v for k,v in cr.items()}
    # self-dual / anti-self-dual combos: J1=(J23+J14)/2 ...  planes (a,b) 0-based: x=0,y=1,z=2,4th=3
    def g(a,b): return J[(a,b)] if (a,b) in J else -J[(b,a)]
    sgn=1
    A=[(g(1,2)+sgn*g(0,3))/2,(g(2,0)+sgn*g(1,3))/2,(g(0,1)+sgn*g(2,3))/2]
    B=[(g(1,2)-sgn*g(0,3))/2,(g(2,0)-sgn*g(1,3))/2,(g(0,1)-sgn*g(2,3))/2]
    out={}
    for nm,T in (('L',A),('R',B)):
        c=comm(T[0],T[1]); nz=np.trace(T[2].conj().T@T[2]).real
        if nz<1e-12: out[nm]='zero'; continue
        s_=(np.trace(-1j*c@T[2].conj().T)/nz).real
        T2=[t/s_ for t in T]; out[nm]=dict(scale=round(float(s_),4),resid=round(float(np.abs(c-1j*s_*T[2]).max()),6),Casimir_eigs=np.round(np.linalg.eigvalsh(sum(t@t for t in T2)),3).tolist())
    return out
R['so4_content_-1_sector_C2R']=so4_content(UR); R['so4_content_-1_sector_W']=so4_content(UW)
def so4_plus(Ux):
    sec=[x for x in sectors(Ux) if x['eps'].real>0][0]; cr=rot_generators(sec)
    def g(a,b): return cr[(a,b)] if (a,b) in cr else -cr[(b,a)]
    A=[(g(1,2)+g(0,3))/2,(g(2,0)+g(1,3))/2,(g(0,1)+g(2,3))/2]; B=[(g(1,2)-g(0,3))/2,(g(2,0)-g(1,3))/2,(g(0,1)-g(2,3))/2]
    out={}
    for nm,T in (('L',A),('R',B)):
        c=comm(T[0],T[1]); nz=np.trace(T[2].conj().T@T[2]).real
        if nz<1e-12: out[nm]='zero'; continue
        s_=(np.trace(-1j*c@T[2].conj().T)/nz).real; T2=[t/s_ for t in T]
        out[nm]=dict(Casimir_eigs=np.round(np.linalg.eigvalsh(sum(t@t for t in T2)),3).tolist())
    return out
R['so4_content_+1_sector_C2R']=so4_plus(UR)
json.dump(R,open('<local-path>','w'),indent=1,default=str)
for k_ in ['A_Q_cycles_the_four_diagonal_moves','A_spectrum_equals_net_at_rotated_k','A_analysis_mirror_mode','E5_sorted_|phase| at k=0.01 and 0.02 (distance to 0/pi)','commutant_dims_of_first_order_G_C2R','so4_content_-1_sector_C2R','so4_content_-1_sector_W','so4_content_+1_sector_C2R']:
    print(k_,':',json.dumps(R[k_],default=str)[:900])
