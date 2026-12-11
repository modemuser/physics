import numpy as np, json, itertools, sys
def graph_torus(D,L):
    n=L**D; idx=lambda c: int(np.ravel_multi_index(c,[L]*D))
    nb=[[] for _ in range(n)]
    for c in itertools.product(range(L),repeat=D):
        v=idx(c)
        for a in range(D):
            for s in (+1,-1):
                d=list(c); d[a]=(d[a]+s)%L; nb[v].append(idx(d))
    return nb
def graph_bcc(L):
    M=2*L; pts=[(x,y,z) for x in range(M) for y in range(M) for z in range(M) if x%2==y%2==z%2]
    ix={p:i for i,p in enumerate(pts)}
    nb=[[] for _ in pts]
    for p in pts:
        for s in itertools.product((1,-1),repeat=3):
            q=tuple((p[i]+s[i])%M for i in range(3)); nb[ix[p]].append(ix[q])
    return nb
def analyse(nb,name):
    n=len(nb); k=len(nb[0]); 
    # arcs (v,j): j-th neighbour. reverse arc of (v,j): (w, j') with nb[w][j']==v  (simple graph assumed; torus L>=3)
    arc={}; 
    for v in range(n):
        for j,w in enumerate(nb[v]): arc[(v,j)]=v*k+j
    rev=np.zeros(n*k,dtype=int)
    for v in range(n):
        for j,w in enumerate(nb[v]):
            jj=[t for t,x in enumerate(nb[w]) if x==v]
            assert len(jj)==1, 'multi-edge'
            rev[v*k+j]=w*k+jj[0]
    G=2.0/k*np.ones((k,k))-np.eye(k)
    Cm=np.kron(np.eye(n),G)
    P=np.zeros((n*k,n*k)); P[rev,np.arange(n*k)]=1
    U=P@Cm   # arc reversal after coin
    ev=np.linalg.eigvals(U)
    A=np.zeros((n,n))
    for v in range(n):
        for w in nb[v]: A[v,w]+=1
    lam=np.linalg.eigvalsh(A)
    E=n*k//2; V=n
    p1=int(np.sum(abs(ev-1)<1e-7)); m1=int(np.sum(abs(ev+1)<1e-7))
    nonflat=ev[(abs(ev-1)>1e-7)&(abs(ev+1)>1e-7)]
    c=np.sort(np.real(nonflat)); 
    pred=[]
    for l in lam:
        if abs(abs(l)-k)<1e-9: continue
        pred+= [l/k,l/k]
    pred=np.sort(pred)
    ok = len(pred)==len(c) and np.max(np.abs(pred-c))<1e-8 if len(pred)==len(c) else False
    bip = np.max(np.abs(lam+lam[::-1]))<1e-8
    r=dict(name=name,V=V,k=k,E=E,bipartite=bool(bip),mult_plus1=p1,mult_minus1=m1,E_minus_V=E-V,spectral_map_ok=bool(ok),n_nonflat=len(nonflat),n_flat=n*k-len(nonflat),flat_frac=(n*k-len(nonflat))/(n*k),n_bands=k)
    print(r); return r
res=[]
for D,L in [(2,4),(2,5),(3,4),(3,3),(4,3),(4,4),(5,3)]:
    res.append(analyse(graph_torus(D,L),f'Z^{D} torus L={L} (d={D-1})'))
for L in (3,4):
    res.append(analyse(graph_bcc(L),f'BCC torus L={L} (3 space dims, cube Z_{2*L})'))
json.dump(res,open('results_d.json','w'),indent=1)
