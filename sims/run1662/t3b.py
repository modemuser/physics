import sys; sys.path.insert(0,'<local-path>')
from t3 import *
import json
R_={}
# exact wide-packet limit: interband amplitude from first-order perturbation at k=0 (no packet): 
def amp_limit(m,pol,ax=0):
    U0=Ustack(np.zeros((1,3)),m)[0]; w,v=np.linalg.eig(U0)
    # eigenvalues e^{-+ i m} (phase +-m): group by phase
    ph=np.angle(w); 
    Pp=sum(np.outer(v[:,i],v[:,i].conj()) for i in range(16) if abs(ph[i]-m)<1e-8 or abs(ph[i]+m)<1e-8 and False)
    # orthonormal projectors via spectral projectors of unitary U0
    def proj(target):
        P=np.eye(16,dtype=complex)
        return None
    # use eigendecomposition of the normal matrix with unitary eigenvectors: Schur
    from scipy.linalg import schur
    T,Z=schur(U0,output='complex'); lam=np.diag(T); phs=np.angle(lam)
    sel_p=np.where(abs(phs+m)<1e-8)[0]; sel_m=np.where(abs(phs-m)<1e-8)[0]   # eigenvalue e^{i phs}; both +-m bands
    Vp=Z[:,sel_p]; Vm=Z[:,sel_m]
    e=np.zeros(3); h=1e-6; e[ax]=h
    dU=(Ustack(e[None],m)[0]-Ustack(-e[None],m)[0])/(2*h)
    # <n|d m> = <n|dU|m>/(lam_m - lam_n)
    lp=np.exp(-1j*m); lm=np.exp(1j*m)
    cp=Vp.conj().T@pol; cm=Vm.conj().T@pol
    # position expectation x = i d/dk : oscillating part: 2 Re[ c_p^* (i) <p|d m> c_m e^{..}]
    Xpm=1j*(Vp.conj().T@dU@Vm)/(lm-lp)       # (<p| i d |m>) matrix
    amp=2*abs(cp.conj()@Xpm@cm)              # amplitude of cos(2 m t + phi) term in x (cube units)
    return float(amp), float(np.linalg.norm(cp)**2), float(np.linalg.norm(cm)**2)
S,gz,Gs=spin_half_states()
pol=np.zeros(16,complex); pol[:8]=S[:,3]
lim={}
for m in (0.05,0.2,0.5,1.0):
    a,wp,wm=amp_limit(m,pol)
    lim[str(m)]=dict(amp_sites=2*a,wp=wp,wm=wm,over_1_2m=2*a*2*m,over_1_2sinm=2*a*2*np.sin(m),pub_z0=np.cos(m)/(2*np.sin(m)),one_over_2m=1/(2*m),one_over_2sinm=1/(2*np.sin(m)),bound=2/np.sin(m)+2/np.sin(m)**2)
    print(m,lim[str(m)])
R_['wide-packet limit (exact interband element), x-polarised left-chiral state, amplitude in sites (1 site = 1/2 cube)']=lim
# max over all polarisations (16-dim unit vectors in L-chiral spin-1/2 subspace, and incl R): random search
rng=np.random.default_rng(2)
best=0
for _ in range(300):
    c=rng.normal(size=8)+1j*rng.normal(size=8); p=np.zeros(16,complex); p[:8]=0; p[:8]=(S@c[:4]) ; p/=np.linalg.norm(p)
    best=max(best,amp_limit(0.2,p)[0]*2)
R_['m=0.2 max over random L-chiral spin-1/2 polarisations: amplitude in sites, vs 1/(2 sin m)']=[best,1/(2*np.sin(0.2))]
# 3D isotropic packets
out3={}
for (m,sig) in ((0.2,8),(0.5,8),(0.2,12)):
    T=140 if m<0.4 else 60
    pol=np.zeros(16,complex); pol[:8]=S[:,3]
    ts,xs=run_zb(m,sig,pol,T,every=1,dim=3,dkfac=4,Nsig=4.5)
    rec=[]
    for ax_ in range(3):
        o=fit_osc(ts,xs[:,ax_],2*m); rec.append((float(o[1]/(2*m)),float(2*o[2])))
    out3[f'm={m},sig={sig}']=rec; print('3D',m,sig,rec,flush=True)
R_['3D isotropic gaussian packet (x,y,z): (fit freq/(2m), amplitude in sites)']=out3
json.dump(R_,open('results_t3b.json','w'),indent=1)
