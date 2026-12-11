# 1+1 (N=2 links) exact check of the T-contact determinant formula on a small torus
import numpy as np, itertools, time, sys
from lib15 import Uwalk
N=2
def Up(p):   # 2N x 2N, p: N phases on forward links
    p=np.asarray(p,float); th=np.concatenate([p,-p]); n=2*N
    Sc=(2.0/n)*np.ones((n,n))-np.eye(n); Rev=np.kron(np.array([[0,1],[1,0]]),np.eye(N))
    return Rev@np.diag(np.exp(1j*th))@Sc
def build_exact(L,g):
    sites=list(itertools.product(range(L),repeat=N)); ns=len(sites); sid={s:i for i,s in enumerate(sites)}
    nl=2*N; dim=ns*nl
    # single walker U = Rev H S in position basis. state index = site*nl + label ; label = sigma_idx*N + i  (sigma_idx 0:+,1:-)
    n=nl; Sc=(2.0/n)*np.ones((n,n))-np.eye(n); Rev=np.kron(np.array([[0,1],[1,0]]),np.eye(N))
    H=np.zeros((dim,dim),complex)
    for s in sites:
        for lab in range(nl):
            sg=1 if lab<N else -1; i=lab%N
            t=list(s); t[i]=(t[i]+sg)%L     # (H psi)(a,(i,sg)) = psi(a+sg e_i,(i,sg))
            H[sid[s]*nl+lab, sid[tuple(t)]*nl+lab]=1
    U=np.kron(np.eye(ns),Rev)@H@np.kron(np.eye(ns),Sc)
    # pair
    U0=np.kron(U,U)
    Tvals=np.array([sum(s)%L for s in sites])
    Pi=np.zeros(dim*dim)
    d=np.zeros((ns,ns))
    for a in range(ns):
        for b in range(ns): d[a,b]=1.0 if Tvals[a]==Tvals[b] else 0.0
    Pi=np.kron(d,np.ones((nl,nl))).reshape(-1)   # careful ordering: kron of (a,b) site blocks with labels
    # state index of pair = (a*nl+la)*dim + (b*nl+lb): build diag directly
    diag=np.zeros(dim*dim)
    idx=0
    for a in range(ns):
        for la in range(nl):
            for b in range(ns):
                for lb in range(nl):
                    diag[(a*nl+la)*dim+(b*nl+lb)]=d[a,b]
    G=np.diag(1+(np.exp(-1j*g)-1)*diag)
    W=G@U0
    return U0,W
def sector_det(L,g,z):
    mom=(2*np.pi/L)*np.arange(L)
    seen=set(); tot=0+0j; Delta=np.exp(-1j*g)-1
    for pa in itertools.product(range(L),repeat=N):
        for pb in itertools.product(range(L),repeat=N):
            # orbit representative: canonical = min over m of (pa+m, pb-m)
            orb=[(tuple((x+m)%L for x in pa),tuple((x-m)%L for x in pb)) for m in range(L)]
            key=min(orb)
            if key in seen: continue
            seen.add(key)
            Pi=np.zeros((16,16),complex)
            for (qa,qb) in orb:
                Ua=Up(mom[list(qa)]); Ub=Up(mom[list(qb)])
                Pi+=np.linalg.inv(z*np.eye(16)-np.kron(Ua,Ub))
            Pi/=L
            M=np.eye(16)-Delta*(z*Pi-np.eye(16))
            tot+=np.log(np.linalg.det(M))
    return tot,len(seen)
for L,g in ((3,np.pi),(3,0.7),(4,np.pi)):
    t0=time.time(); U0,W=build_exact(L,g)
    # check unitarity
    print('L',L,'g',round(g,3),'dim',U0.shape[0],'unitary',np.abs(W@W.conj().T-np.eye(len(W))).max())
    ew=np.linalg.eigvals(W); e0=np.linalg.eigvals(U0)
    for z in (1.3*np.exp(0.7j),0.8*np.exp(2.1j)):
        lhs=np.sum(np.log(z-ew))-np.sum(np.log(z-e0))
        rhs,no=sector_det(L,g,z)
        print('   z=',np.round(z,3),'log det ratio exact',np.round(lhs,10),' sector formula',np.round(rhs,10),'orbits',no,' |diff of exp|',abs(np.exp(lhs)-np.exp(rhs)),time.time()-t0)
