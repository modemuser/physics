"""run1648 part F: stationary frozen share of a marking body on the 3^4 torus (648 states), density matrix.
configs: A body = S_theta at place 0 only + marking at place 0 only; B uniform S_theta everywhere, marking at place 0 only; C uniform theta, marking everywhere.
Pf = frozen-band projector (six flat bands) of the massless walk (same zero-sum eigenspaces for every theta)."""
import numpy as np, itertools, json, sys, time
sys.path.insert(0,'<local-path>')
from lib import *
L=3; D=4; q=8; N=L**D*q
_,v,rev=links(D)
sites=np.array(list(itertools.product(range(L),repeat=D)))
def buildU(th_place):
    S=np.zeros((L,)*D+(q,q),complex)
    for i,x in enumerate(sites): S[tuple(x)]=Sth(q,th_place[i]) if th_place[i]!=0 else S8(q)
    U=np.zeros((N,N),complex)
    for k in range(N):
        e=np.zeros(N,complex); e[k]=1
        U[:,k]=step(e.reshape((L,)*D+(q,)),D,S=S).ravel()
    return U
# frozen projector from massless
ps=2*np.pi*np.arange(L)/L
grid=np.array(np.meshgrid(*([ps]*D),indexing='ij')).reshape(D,-1).T
u=np.ones(q)/np.sqrt(q)
def realspace(Pp):
    M=np.zeros((N,N),complex)
    for k in range(N):
        e=np.zeros(N,complex); e[k]=1
        h=np.fft.fftn(e.reshape((L,)*D+(q,)),axes=tuple(range(D))).reshape(-1,q)
        h=np.einsum('nij,nj->ni',Pp,h)
        M[:,k]=np.fft.ifftn(h.reshape((L,)*D+(q,)),axes=tuple(range(D))).ravel()
    return M
Pf_p=np.zeros((len(grid),q,q),complex)
for n,p in enumerate(grid):
    Ub=bloch(p,D); K=[u]
    for _ in range(5): K.append(Ub.conj().T@K[-1])
    K=np.array(K).T; Uk,s,_=np.linalg.svd(K); r=int((s>1e-9*s[0]).sum())
    Pf_p[n]=np.eye(q)-Uk[:,:r]@Uk[:,:r].conj().T
Pf=realspace(Pf_p)
print('trPf/N',Pf.trace().real/N,flush=True)
idxp=np.arange(N)//q
def schur(gam):  # gam per place array
    gx=gam[idxp]
    M=np.where(idxp[:,None]==idxp[None,:],(1-gx)[:,None],(1-gx)[:,None]*(1-gx)[None,:])
    np.fill_diagonal(M,1.0); return M
fwd=np.zeros(q); fwd[:4]=0.5       # forward links (+n_i) weight, 'F'
def run(U,Mk,rho,T,bodyidx=0):
    rows=[]
    Fop=np.zeros(N); 
    for t in range(T+1):
        w=np.real(np.diag(rho)).reshape(-1,q)
        rows.append(dict(t=t,f=float((Pf*rho.T).sum().real),w0=float(w[bodyidx].sum()),FB0=float(w[bodyidx,:4].sum()-w[bodyidx,4:].sum())))
        rho=Mk*(U@rho@U.conj().T)
    return rows
res=[]
T=int(sys.argv[1]) if len(sys.argv)>1 else 300
for th in [0.3,0.8,np.pi/2]:
    for gam in [1.0,0.3]:
        for cfg in 'ABC':
            thp=np.zeros(len(sites)); 
            if cfg=='A': thp[0]=th
            else: thp[:]=th
            U=buildU(thp)
            g=np.zeros(len(sites)); 
            if cfg=='C': g[:]=gam
            else: g[0]=gam
            Mk=schur(g)
            # initial states: forward-only at place 0; uniform vector at place 0 (rest); single link
            starts={}
            ph=np.zeros(N,complex); ph[:4]=0.5; starts['forward_only']=ph
            pu=np.zeros(N,complex); pu[:8]=1/np.sqrt(8); starts['rest_uniform']=pu
            pl=np.zeros(N,complex); pl[0]=1; starts['single_link']=pl
            for nm,psi in starts.items():
                psi=psi/np.linalg.norm(psi)
                t0=time.time()
                rows=run(U,Mk,np.outer(psi,psi.conj()),T)
                fl=[r['f'] for r in rows]
                res.append(dict(theta=th,gamma=gam,cfg=cfg,start=nm,f0=fl[0],f_T=fl[-1],f_mean_last50=float(np.mean(fl[-50:])),
                    w0_mean=float(np.mean([r['w0'] for r in rows[-100:]])),FB0_first20=[round(r['FB0'],3) for r in rows[:20]],secs=time.time()-t0))
                print({k:(round(x,4) if isinstance(x,float) else x) for k,x in res[-1].items() if k!='FB0_first20'},flush=True)
                json.dump(res,open('<local-path>','w'),indent=1)
