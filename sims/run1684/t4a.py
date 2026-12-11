import os; os.chdir('<local-path>')
os.environ.setdefault('OMP_NUM_THREADS','2')
import sys; sys.path.insert(0,'<local-path>')
from lib84 import *
import json
# sea + one extra walker (positive band packet), uniform field via link phase a(t)=eps*t (q -> q - a). Exact: per-q evolution.
N=64; m=0.25; qs=2*np.pi*np.arange(N)/N; q0=0.5; sig=0.25
def bands(q,a):
    Tq,Zq=sl.schur(U0k(q-a,m),output='complex'); e=-np.angle(np.diag(Tq)); return Zq[:,e>0],Zq[:,e<0],e
out={}
for Tn in (314,157,63):
    T=Tn; eps=2*np.pi/T
    if True:
        sea={j:bands(qs[j],0)[1] for j in range(N)}      # 16x8 orbitals per q
        # body: positive-band state of max-L weight, gaussian in q
        body={}; amp={}
        for j in range(N):
            d=((qs[j]-q0+np.pi)%(2*np.pi)-np.pi)
            if abs(d)<4*sig:
                Pp,_,_=bands(qs[j],0); Pr=np.diag([1.]*8+[0.]*8); w,v=np.linalg.eigh(Pp.conj().T@Pr@Pp); body[j]=Pp@v[:,-1]; amp[j]=np.exp(-d**2/(2*sig**2))
        nrm=np.sqrt(sum(a**2 for a in amp.values())); amp={j:a/nrm for j,a in amp.items()}
        coh=[]; 
        for t in range(T):
            a=eps*(t+0.5)
            for j in range(N):
                M=U0k(qs[j]-a,m); sea[j]=M@sea[j]
                if j in body: body[j]=M@body[j]
            if t%10==0:
                # L-R coherence of the body: <psi_L^dag psi_R> summed over q (diagonal in q) : sum |amp|^2 * 2 Re( vL^dag  T vR ) with the 8x8 block pairing L(i)<->R(i)
                c=sum(amp[j]**2*np.vdot(body[j][:8],body[j][8:]) for j in body); coh.append((t,float(abs(c))))
        # final measurements with instantaneous bands at a_final
        a=eps*T; n_e=0; n_h=0; ne_b=0; nbq=0; qmean=0
        for j in range(N):
            Pp,Pm,e=bands(qs[j],a)
            n_e+=np.linalg.norm(Pp.conj().T@sea[j])**2          # electrons of the sea in positive bands
            n_h+=8-np.linalg.norm(Pm.conj().T@sea[j])**2         # holes in negative bands
            if j in body: ne_b+=amp[j]**2*np.linalg.norm(Pp.conj().T@body[j])**2; qmean+=amp[j]**2*qs[j]
        # q mean shift of the body (momentum in the moving gauge = q - a)
        out[f'eps{eps}_T{T}']=dict(eps=eps,T=T,a_final=a,sea_electrons_in_positive_bands=float(n_e),sea_holes_in_negative_bands=float(n_h),
            body_weight_in_positive_bands=float(ne_b),body_mean_kinetic_q=float(qmean-a),initial_q0=q0,
            LR_coherence_samples=coh[:8],LZ_pairs_expected=float(12*N*np.exp(-0.19842959718338685/eps)*(a/(2*np.pi))))
        print(out[f'eps{eps}_T{T}'])
json.dump(out,open('results_t4a.json','w'),indent=1)
