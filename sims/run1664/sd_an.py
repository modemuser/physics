import sys, json, numpy as np
sys.argv=['sd.py','none','8','1']
src=open('<local-path>').read().split("if name == 'cl3':")[0]
exec(src)
name_list=['net','Vst','Um']
builders={'net':(Ntick,8),'Vst':(lambda k:Vtick(k,L),8),'Um':(lambda k:Umtick(k,0.3),16)}
OUT={}
def fit_slope(sig,y,lo,hi):
    m=(sig>=lo)&(sig<=hi)&(y>0)
    p=np.polyfit(np.log(sig[m]),np.log(y[m]),1); return -2*p[0]
for nm in name_list:
    A=np.load(f'<local-path>'); S=A.shape[0]-1; bld,n=builders[nm]
    P=(np.abs(A)**2).sum((1,2))/n
    # flat eigenvalues: those of U(k) that do not depend on k
    rng=np.random.default_rng(1); k1=rng.uniform(-6,6,(3,3))
    ev=np.linalg.eigvals(bld(k1)); flat=[]
    for lam in ev[0]:
        if all(np.min(abs(ev[i]-lam))<1e-8 for i in (1,2)) and not any(abs(lam-f)<1e-8 for f in flat): flat.append(lam)
    # projectors on the 48^3 grid
    Ng=40; ks=-2*np.pi+4*np.pi*np.arange(Ng)/Ng; g=np.meshgrid(ks,ks,ks,indexing='ij'); kk=np.stack([x.ravel() for x in g],1)
    Pi={}
    for f in flat:
        acc=np.zeros((n,n),complex)
        for ch in np.array_split(np.arange(kk.shape[0]),40):
            U=bld(kk[ch]); M=U-f*np.eye(n)[None]
            u,s,vh=np.linalg.svd(M); null=(s<1e-7)
            V=vh.conj().transpose(0,2,1)*null[:,None,:]      # columns of V where s small
            acc+=np.einsum('kia,kja->ij',V,V.conj())
        Pi[f]=acc/kk.shape[0]
    sig=np.arange(S+1)
    Af=np.zeros_like(A)
    for f,Pm in Pi.items(): Af+=(f**sig)[:,None,None]*Pm[None]
    Am=A-Af
    Pf=(np.abs(Af)**2).sum((1,2))/n; Pm_=(np.abs(Am)**2).sum((1,2))/n; Cx=2*np.real((Af.conj()*Am).sum((1,2)))/n
    rank=sum(np.trace(Pm).real for Pm in Pi.values())
    ev_=sig%2==0
    print(nm,'flat eigenvalue phases',np.round(np.angle(flat),4),'rank of flat part (trace of sum of projectors, avg)',round(float(rank),4),'N',A.shape)
    print('  P_total even sigma 0..140 step 20:',[round(float(P[s]),5) for s in range(0,S+1,20)])
    print('  P_flat  even:',[round(float(Pf[s]),5) for s in range(0,S+1,20)])
    print('  P_move  even:',[ '%.3e'%Pm_[s] for s in range(20,S+1,20)])
    print('  cross   even:',[ '%.3e'%Cx[s] for s in range(20,S+1,20)])
    sg=sig.astype(float)
    ds_move=fit_slope(sg[ev_],Pm_[ev_],30,S*0.8); ds_move2=fit_slope(sg[ev_],Pm_[ev_],15,40)
    # envelope of the cross term: |Cx| windowed max
    def env(y):
        out=[]; 
        for s in range(20,S-6,2): out.append(np.max(np.abs(y[s:s+8:2])))
        return np.array(out)
    e=env(Cx); sg2=np.arange(20,S-6,2).astype(float)
    ds_cross=fit_slope(sg2,e,20,S-10)
    # local d_s on smoothed P_total - P_flat
    dP=P-Pf
    print('  d_s from P_move power-law fit (sigma 30..0.8S):',round(ds_move,2),' (15..40):',round(ds_move2,2),' envelope of cross term:',round(ds_cross,2))
    # raw d_s of total P at even sigma
    def raw(P,s1,s2): return -2*np.log(P[s2]/P[s1])/np.log(s2/s1)
    print('  raw d_s of P_total at even sigma pairs (2,4),(4,6),(6,8),(8,10):',[round(float(raw(P,a,a+2)),2) for a in (2,4,6,8)] if (P[2:12:2]>0).all() else 'n/a')
    OUT[nm]=dict(flat_phases=np.angle(flat).tolist(),flat_rank=float(rank),P_total=P[::2].tolist(),P_flat=Pf[::2].tolist(),P_move=Pm_[::2].tolist(),ds_move_30_08S=float(ds_move),ds_move_15_40=float(ds_move2),ds_cross_envelope=float(ds_cross),
                P_plateau_even=float(Pf[ev_][-1]),P_plateau_odd=float(Pf[~ev_][-1]))
json.dump(OUT,open('<local-path>','w'))
