import numpy as np, itertools, json
from lib import *
OUT={}
D=4;q=8;L=6
_,v,rev=links(D)
def edge_state(L,D,edges,lam):
    """edges: dict {(y tuple, i): a}. psi(y,i)=a ; psi(y+n_i,-i)=-lam a"""
    psi=np.zeros((L,)*D+(2*D,),complex)
    for (y,i),a in edges.items():
        y=tuple(np.array(y)%L); y2=list(y); y2[i]=(y2[i]+1)%L
        psi[y+(i,)]+=a; psi[tuple(y2)+(D+i,)]+=-lam*a
    return psi
def plaq(y,i,j,lam):
    y=np.array(y); yi=y.copy(); yi[i]+=1; yj=y.copy(); yj[j]+=1
    par=lambda z: (-1)**(int(np.sum(z))%2) if lam==-1 else 1
    e={}
    for (z,k,s) in [(y,i,1),(yi,j,1),(yj,i,-1),(y,j,-1)]:
        e[(tuple(z),k)]=e.get((tuple(z),k),0)+s*par(z)*0.5
    return e
res={}
for lam in (1,-1):
    # check lam=-1: place L even required for staggering
    errs=[];wts=[];support=[]
    for (i,j) in itertools.combinations(range(4),2):
        psi=edge_state(L,D,plaq((1,1,1,1),i,j,lam),lam)
        new=step(psi,D)
        errs.append(float(np.abs(new-lam*psi).max()))
        ps=psi.sum(-1); wts.append(float(np.abs(ps).max()))
        support.append((int((np.abs(psi)>1e-12).sum()), float((np.abs(psi)**2).sum())))
    res[f'lam{lam}']=dict(max_err=max(errs),max_placesum=max(wts),support_norm=support[0])
OUT['plaquette_states']=res
# exhaustive: smallest support of any eigenvector with lam=+-1: edge states have both ends. min cycle length in Z^4 is 4 -> 8 links
# rank counts on torus L=4: span of plaquette states
for L in (4,):
    for lam in (1,-1):
        vecs=[]
        for y in itertools.product(range(L),repeat=4):
            for (i,j) in itertools.combinations(range(4),2):
                vecs.append(edge_state(L,D,plaq(y,i,j,lam),lam).ravel())
        M=np.array(vecs); r=np.linalg.matrix_rank(M,tol=1e-9)
        # total eigen-space dim of U at lam on torus
        N=L**4*8
        # dimension via Bloch: count eigenvalues exactly lam over all p
        cnt=0
        for j in itertools.product(range(L),repeat=4):
            w=np.linalg.eigvals(bloch(2*np.pi*np.array(j)/L,4))
            cnt+=int((np.abs(w-lam)<1e-7).sum())
        OUT[f'rank_plaquette_span_L{L}_lam{lam}']=int(r)
        OUT[f'eigenspace_dim_L{L}_lam{lam}']=cnt
        OUT[f'generic_per_place_L{L}']=3*L**4
# per-p Bloch: exactly flat count at random p, and plaquette-vector ranks
rng=np.random.default_rng(3)
def plaq_vec_p(p,lam,i,j):
    # Bloch vector of plaquette state at momentum p: build on big torus? analytic from edges: a_k edge at y with amplitude -> link amplitudes
    pass
for d in (1,2,3,4,5):
    Dd=d+1;qd=2*Dd; c=[]
    for _ in range(5):
        p=rng.uniform(0,2*np.pi,Dd)
        w=np.linalg.eigvals(bloch(p,Dd)); fl=int((np.abs(np.abs(w.real)-1)<1e-9).sum()*1)
        c.append(fl)
    OUT[f'd{d}_flat_bands_at_random_p']=c
    OUT[f'd{d}_q_minus_2']=qd-2
    from math import comb
    OUT[f'd{d}_pairs']=comb(Dd,2)
# Bloch ranks of plaquette vectors for D=4: Fourier of plaquette states on torus L=6 at momentum p0 = 2pi*j/6
Lb=6
def plaq_bloch(j,lam,i,jj):
    # sum over translations y of psi_plaq(y) e^{-i p y} restricted to place 0 -> 8-vector
    pvec=2*np.pi*np.array(j)/Lb
    psi=edge_state(Lb,4,plaq((0,0,0,0),i,jj,lam),lam)
    # Fourier transform at momentum p: sum_x psi(x) e^{-i p x}
    out=np.zeros(8,complex)
    for x in itertools.product(range(Lb),repeat=4):
        a=psi[x]
        if np.abs(a).max()>0: out+=a*np.exp(-1j*np.dot(pvec,x))
    return out
for lam in (1,-1):
  for j in [(1,2,0,1),(1,0,2,3)]:
    P={pair:plaq_bloch(j,lam,*pair) for pair in itertools.combinations(range(4),2)}
    OUT[f'plaq_rank_all_lam{lam}_j{j}']=int(np.linalg.matrix_rank(np.array(list(P.values())),tol=1e-9))
    rk={}
    for tri in itertools.combinations(list(P),3):
        rk[str(tri)]=int(np.linalg.matrix_rank(np.array([P[t] for t in tri]),tol=1e-9))
    OUT[f'triples_independent_lam{lam}_j{j}']=[k for k,r in rk.items() if r==3]
    OUT[f'triples_dependent_lam{lam}_j{j}']=[k for k,r in rk.items() if r<3]
    # is each Bloch plaquette vector exactly a frozen eigenvector?
    U=bloch(2*np.pi*np.array(j)/Lb,4)
    OUT[f'bloch_plaq_eig_err_lam{lam}_j{j}']=max(float(np.abs(U@P[t]-lam*P[t]).max()) for t in P)
# flow/weight on plaquette: forward minus backward weight per corner, space vectors
psi=edge_state(6,4,plaq((1,1,1,1),0,1,1),1)
w=np.abs(psi)**2
per=[]
for x in itertools.product(range(6),repeat=4):
    if w[x].sum()>0:
        per.append(dict(x=x,weight=float(w[x].sum()),tflow=float(w[x][:4].sum()-w[x][4:].sum()),space=[float(w[x][i]-w[x][4+i]) for i in range(4)]))
OUT['plaquette_corner_weights']=per
OUT['plaquette_total_weight']=float(w.sum())
OUT['plaquette_total_tflow']=sum(p['tflow'] for p in per)
json.dump(OUT,open('<local-path>','w'),indent=1,default=str)
print(json.dumps(OUT,indent=1,default=str))
