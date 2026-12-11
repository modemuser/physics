from common import *
import pickle, time
OUT=[]
def say(*a):
    s=" ".join(str(x) for x in a); print(s,flush=True); OUT.append(s)
t0=time.time()
# all A2s
A2s=set()
for a in range(240):
    for b in range(240):
        if PR[a,b]==-1:
            c=IDX[tuple(int(x) for x in R[a]+R[b])]
            A2s.add(frozenset([a,b,c,int(NEG[a]),int(NEG[b]),int(NEG[c])]))
A2l=sorted(A2s,key=sorted); A2id={s:i for i,s in enumerate(A2l)}
n=len(A2l); say("A2 sub-root-systems of E8:",n)
mask=[np.zeros(240,bool) for _ in range(n)]
for i,s in enumerate(A2l): mask[i][list(s)]=True
orth=np.zeros((n,n),bool)
for i in range(n):
    ri=sorted(A2l[i])
    ok=(PR[ri][:,:]==0).all(axis=0)   # roots orthogonal to all of A2_i
    for j in range(n):
        orth[i,j]=ok[sorted(A2l[j])].all()
say("each A2 has", set(orth.sum(1)), "orthogonal A2s (E6 x A2 -> E6 has 40/... )")
quads=[]
for i in range(n):
    nb=[j for j in range(i+1,n) if orth[i,j]]
    for a,j in enumerate(nb):
        nb2=[k for k in nb[a+1:] if orth[j,k]]
        for b,k in enumerate(nb2):
            for l in nb2[b+1:]:
                if orth[k,l]: quads.append((i,j,k,l))
say("A2^4 sub-root-systems (4 mutually orthogonal A2):",len(quads), "time",round(time.time()-t0))
def lattice_index(q):
    # basis: two simple roots each
    vs=[]
    for i in q:
        s=sorted(A2l[i]); a=s[0]
        b=[x for x in s if PR[a,x]==-1][0]; vs+= [R[a],R[b]]
    return abs(round(np.linalg.det(np.array(vs,dtype=float))))
idxs=collections.Counter(lattice_index(q) for q in quads[:500]); say("lattice index of A2^4 in E8 (det of generators; E8 unimodular), sample 500:",dict(idxs))
q0=quads[0]
# stabilizer image in S4
def proj_data(q):
    # for each factor, projection of each root onto plane (scaled by 3, integer)
    P=[]
    for i in q:
        s=sorted(A2l[i]); a=s[0]; b=[x for x in s if PR[a,x]==-1][0]
        B=np.array([R[a],R[b]],dtype=np.int64)         # 2x8
        Gm=B@C8@B.T                                    # [[2,-1],[-1,2]]
        # projection of v: B^T Gm^-1 (B C v) ; Gm^-1 = 1/3 [[2,1],[1,2]]
        Ginv3=np.array([[2,1],[1,2]])
        P.append(((R@C8@B.T)@Ginv3)@B)                 # 240x8, = 3*proj
    return P
def aut_A2(i):
    s=sorted(A2l[i]); a=s[0]; b=[x for x in s if PR[a,x]==-1][0]
    rts=[x for x in s]
    out=[]
    for x in rts:
        for y in rts:
            if PR[x,y]==-1: out.append((x,y))
    return a,b,out   # maps (a,b)->(x,y): 12 of them
def stab_image(q):
    P=proj_data(q); res={}
    w=np.random.RandomState(1).randint(1,2**40,size=8).astype(np.int64)
    target=np.sort((3*R)@w)
    for perm in itertools.permutations(range(4)):
        # image of factor i is plane of factor perm[i]; build image vectors PH[i][m] (240x8, = 3*phi(proj))
        PH=[]
        for i in range(4):
            j=perm[i]; si=sorted(A2l[q[i]]); a=si[0]; b=[x for x in si if PR[a,x]==-1][0]
            _,_,auts=aut_A2(q[j]) if False else (None,None,[(x,y) for x in A2l[q[j]] for y in A2l[q[j]] if PR[x,y]==-1])
            # coordinates of proj in basis (a,b): coefficient vectors
            B=np.array([R[a],R[b]],dtype=np.int64); Ginv3=np.array([[2,1],[1,2]])
            coef=(R@C8@B.T)@Ginv3          # 240x2 = 3*coefficients
            lst=[]
            for (x,y) in auts:
                lst.append(coef[:,0:1]*R[x][None,:]+coef[:,1:2]*R[y][None,:])
            PH.append(np.array(lst))       # 12x240x8
        cnt=0
        for m in itertools.product(range(12),repeat=4):
            pass
        # vectorised: hash is linear => sum of hashes
        H=[ (PH[i]@w) for i in range(4)]    # 12x240
        tot=H[0][:,None,None,None,:]+H[1][None,:,None,None,:]+H[2][None,None,:,None,:]+H[3][None,None,None,:,:]  # 12^4 x240
        tot=tot.reshape(-1,240)
        ok=np.isin(tot,target).all(axis=1)
        res[perm]=int(ok.sum())
    return res
res=stab_image(q0)
good={p:c for p,c in res.items() if c}
say("image of Stab_W(E8)(A2^4) in S_4 on the four factors: realised permutations",len(good),"of 24; counts per permutation (isometries restricted to be root-preserving):",sorted(set(good.values())),"; stabiliser order",sum(res.values()))
say("(isometry hash test uses a linear hash; accepted maps send all 240 roots to roots, so lie in Aut(E8)=W(E8))")
pickle.dump(dict(A2l=[sorted(s) for s in A2l],quads=quads),open('quads.pkl','wb'))
json.dump(dict(OUT=OUT),open('p3.json','w'))
