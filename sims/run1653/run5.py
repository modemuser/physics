import numpy as np, json
from lib import *
exec(open('run3.py').read().split('# series:')[0].split('# check Vprobe')[0])  # defs F,Ufw,Ubw,Vstar,Vprobe
U0=Vstar(np.zeros(3)); w0,v0=np.linalg.eigh((U0+U0.T)/2); h=1e-6
eps=np.zeros((3,3,3)); 
for a,b,c in ((0,1,2),(1,2,0),(2,0,1)): eps[a,b,c]=1; eps[a,c,b]=-1
OUT={}
for nm,Uf in (('Vstar',Vstar),('probe',Vprobe),('net',lambda k: Rev@D(np.asarray(k,float))@S8)):
    for lam in (1,-1):
        Vs=v0[:,abs(w0-lam)<1e-8]
        G=[-1j*lam*(Vs.conj().T@((Uf(h*np.eye(3)[a])-Uf(-h*np.eye(3)[a]))/(2*h))@Vs) for a in range(3)]
        d=G[0].shape[0]
        # commutator test: [G_a,G_b] = i c eps_abc G_c with c in {+-1,+-1/2}
        best=None
        for c in (1,-1,.5,-.5):
            e=max(abs(G[a]@G[b]-G[b]@G[a]-1j*c*sum(eps[a,b,cc]*G[cc] for cc in range(3))).max() for a in range(3) for b in range(3))
            if best is None or e<best[1]: best=(c,e)
        # restrict to range of G (nonzero part)
        S=sum(g@g for g in G); w,v=np.linalg.eigh(S)
        OUT[nm+str(lam)]=dict(dim=d,best_c=best[0],comm_err=float(best[1]),eig_SumG2=w.round(4).tolist())
        print(nm,lam,OUT[nm+str(lam)])
        if nm=='Vstar':
            # on the non-null subspace of sumG2
            sel=w>1e-6; Vv=v[:,sel]; Gr=[Vv.conj().T@g@Vv for g in G]
            for c in (1,.5):
                e=max(abs(Gr[a]@Gr[b]-Gr[b]@Gr[a]-1j*c*sum(eps[a,b,cc]*Gr[cc] for cc in range(3))).max() for a in range(3) for b in range(3))
                print('   restricted to nonnull part dim',Vv.shape[1],'c=',c,'err',e)
                OUT[nm+str(lam)]['restricted_c%s'%c]=float(e)
json.dump(OUT,open('<local-path>','w'),indent=1)
