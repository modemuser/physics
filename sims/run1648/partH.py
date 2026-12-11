"""run1648 part H: f* of a one-place marking body = Tr(Pf Pi_V)/dim V, V = smallest U-invariant subspace containing the eight link vectors of the body place (massless walk). Checks L=3 against the density-matrix value 0.19247, then L=4,5,6 (and L=2)."""
import sys, numpy as np, itertools, json, time
sys.path.insert(0,'<local-path>')
from lib import *
D=4;q=8
out=[]
for L in [2,3,4,5,6]:
    t0=time.time()
    N=L**D*q
    ps=2*np.pi*np.arange(L)/L
    grid=np.array(np.meshgrid(*([ps]*D),indexing='ij')).reshape(D,-1).T
    u=np.ones(q)/np.sqrt(q)
    Pf_p=np.zeros((len(grid),q,q),complex)
    for n,p in enumerate(grid):
        Ub=bloch(p,D); K=[u]
        for _ in range(5): K.append(Ub.conj().T@K[-1])
        K=np.array(K).T; Uk,s,_=np.linalg.svd(K); r=int((s>1e-9*s[0]).sum())
        Pf_p[n]=np.eye(q)-Uk[:,:r]@Uk[:,:r].conj().T
    def Pf(psi):
        h=np.fft.fftn(psi.reshape((L,)*D+(q,)),axes=tuple(range(D))).reshape(-1,q)
        h=np.einsum('nij,nj->ni',Pf_p,h)
        return np.fft.ifftn(h.reshape((L,)*D+(q,)),axes=tuple(range(D))).ravel()
    def U(psi): return step(psi.reshape((L,)*D+(q,)),D).ravel()
    # block Krylov
    basis=np.zeros((0,N),complex)
    new=[]
    for l in range(q):
        e=np.zeros(N,complex); e[l]=1; new.append(e)
    def add(vs,basis):
        added=[]
        for v in vs:
            for _ in range(2):
                if len(basis): v=v-basis.conj()@v@basis if False else v-(basis.T@(basis.conj()@v))
                for a in added: v=v-a*(a.conj()@v)
            nv=np.linalg.norm(v)
            if nv>1e-7: added.append(v/nv)
        return added
    while new:
        a=add(new,basis)
        if not a: break
        basis=np.vstack([basis]+[x[None,:] for x in a]) if len(basis) else np.array(a)
        new=[U(x) for x in a]
        if basis.shape[0]>=N: break
    dimV=basis.shape[0]
    trPf=sum((b.conj()@Pf(b)).real for b in basis)
    r=dict(L=L,N=N,dimV=int(dimV),trPf_on_V=float(trPf),f_star=float(trPf/dimV),trPf_over_N=float(sum(np.trace(P).real for P in Pf_p)/N),secs=time.time()-t0)
    print(r,flush=True); out.append(r)
    json.dump(out,open('<local-path>','w'),indent=1)
