import numpy as np, itertools, json
def cartan(n):
    edges=[(1,3),(3,4),(2,4)]+[(k,k+1) for k in range(4,n)]
    C=2*np.eye(n,dtype=int)
    for a,b in edges: C[a-1,b-1]=C[b-1,a-1]=-1
    return C
out={}
for n in (12,13,14):
    C=cartan(n); C8=C[:8,:8]; C8i=np.round(np.linalg.inv(C8)).astype(int)
    assert (C8@C8i==np.eye(8)).all()
    # complement basis: beta_k = alpha_k - sum_j c_j alpha_j, c = C8i (alpha_j,alpha_k)
    r=n-8; Bm=np.zeros((r,n),int)
    for a,k in enumerate(range(8,n)):
        c=C8i@C[:8,k]; Bm[a,k]=1; Bm[a,:8]=-c
    G=Bm@C@Bm.T
    assert (Bm@C[:,:8]==0).all()
    ev=np.linalg.eigvalsh(G)
    # null vectors with small coefficients, mutual product -1
    R=range(-2,3) if n<14 else range(-2,3)
    vecs=[]
    for c in itertools.product(R,repeat=r):
        c=np.array(c)
        if c.any() and c@G@c==0: vecs.append(c)
    vecs=np.array(vecs)
    # clique of size r+... find n-8 = r null vectors with pairwise -1 (all share same sign of time)
    Gv=vecs@G@vecs.T
    N=len(vecs); adj=(Gv==-1)
    # greedy/backtracking clique of size r+... N links = r+? : number of links = n-8
    L=n-8
    best=None
    def bt(cl,cand):
        global best
        if len(cl)==L: best=cl[:]; return True
        for i in cand:
            if bt(cl+[i],[j for j in cand if j>i and adj[i,j]]): return True
        return False
    bt([],list(range(N)))
    links=vecs[best]
    Gl=links@G@links.T
    # index of the link span in the complement lattice
    idx=abs(round(np.linalg.det(links.astype(float))))
    out[n]=dict(rank=r,gram_complement=G.tolist(),det=int(round(np.linalg.det(G))),eig=np.round(ev,4).tolist(),n_null_small=int(N),links_in_basis=links.tolist(),links_gram=Gl.tolist(),index_of_link_span=int(idx))
    print(n,'det',out[n]['det'],'eig',out[n]['eig'],'nnull',N,'links gram off-diag',set(Gl[~np.eye(L,dtype=bool)].tolist()),'diag',set(np.diag(Gl).tolist()),'index',idx)
json.dump(out,open('A0.json','w'))
