import numpy as np, itertools, json, sys, time
from lib import *
L=int(sys.argv[1]); gammas=[float(x) for x in sys.argv[2].split(',')]; T=int(sys.argv[3])
D=4;q=8;N=L**D*q
_,v,rev=links(D)
# dense U via basis
def Ustep(psi): return step(psi,D)
U=np.zeros((N,N),complex)
for k in range(N):
    e=np.zeros(N,complex); e[k]=1
    U[:,k]=Ustep(e.reshape((L,)*D+(q,))).ravel()
print('unitary err',np.abs(U.conj().T@U-np.eye(N)).max(),flush=True)
# projectors
ps=2*np.pi*np.arange(L)/L
grid=np.array(np.meshgrid(*([ps]*D),indexing='ij')).reshape(D,-1).T
u=np.ones(q)/np.sqrt(q)
Pf_p=np.zeros((len(grid),q,q),complex); Pm_p=np.zeros_like(Pf_p)
for n,p in enumerate(grid):
    Ub=bloch(p,D); K=[u]
    for _ in range(5): K.append(Ub.conj().T@K[-1])
    K=np.array(K).T; Uk,s,_=np.linalg.svd(K); r=int((s>1e-9*s[0]).sum())
    Pm_p[n]=Uk[:,:r]@Uk[:,:r].conj().T; Pf_p[n]=np.eye(q)-Pm_p[n]
def realspace(Pp):
    M=np.zeros((N,N),complex)
    for k in range(N):
        e=np.zeros(N,complex); e[k]=1
        h=np.fft.fftn(e.reshape((L,)*D+(q,)),axes=tuple(range(D))).reshape(-1,q)
        h=np.einsum('nij,nj->ni',Pp,h)
        M[:,k]=np.fft.ifftn(h.reshape((L,)*D+(q,)),axes=tuple(range(D))).ravel()
    return M
Pf=realspace(Pf_p); Pm=np.eye(N)-Pf
# verify Pf commutes with U
print('[U,Pf]',np.abs(U@Pf-Pf@U).max(),'tr Pf',Pf.trace().real,'N',N,'share',Pf.trace().real/N,flush=True)
OUT=dict(L=L,tr_Pf_over_N=float(Pf.trace().real/N),comm=float(np.abs(U@Pf-Pf@U).max()))
# initial states: mobile band plane wave, frozen plane wave
j=(1,1,0,1) if L>2 else (1,0,0,0)
p=2*np.pi*np.array(j)/L
Ub=bloch(p,D); w,V=np.linalg.eig(Ub)
cm=np.mean(np.cos(p)); idx=[i for i in range(q) if abs(np.cos(np.angle(w[i]))-cm)<1e-7]
OUT['omega']=float(np.angle(w[idx[0]]))
x=np.array(list(itertools.product(range(L),repeat=D)))
ph=np.exp(1j*(x@p))
def plane(vec): 
    psi=(ph[:,None]*vec[None,:]).reshape(-1); return psi/np.linalg.norm(psi)
psi_m=plane(V[:,idx[0]])
fz=[i for i in range(q) if i not in idx]
psi_f=plane(V[:,fz[0]])
# single link start
psi_l=np.zeros(N,complex); psi_l[0]=1
def run(psi0,gamma):
    a=(1-gamma)**2
    Mk=np.full((N,N),a)
    idxp=np.arange(N)//q
    same=idxp[:,None]==idxp[None,:]
    Mk[same]=1-gamma
    np.fill_diagonal(Mk,1.0)
    rho=np.outer(psi0,psi0.conj()); rows=[]
    for t in range(T+1):
        rows.append(float((Pf*rho.T).sum().real))   # tr(Pf rho)
        Y=U@rho@U.conj().T
        rho=Mk*Y
    return rows
for g in gammas:
    t0=time.time()
    OUT[f'gamma{g}']=dict(mobile_start=run(psi_m,g),frozen_start=run(psi_f,g),link_start=run(psi_l,g))
    print('gamma',g,'done',time.time()-t0,[round(OUT[f"gamma{g}"][k][-1],4) for k in OUT[f"gamma{g}"]],flush=True)
json.dump(OUT,open(f'<local-path>','w'))
