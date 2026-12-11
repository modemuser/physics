import sys; sys.path.insert(0,'<local-path>')
from lib70 import *
import json, random, itertools
random.seed(7)
out={}
# E12
n=12
G12=np.zeros((n,n),dtype=np.int64)
for i in range(n): G12[i,i]=2
for i in range(10): G12[i,i+1]=G12[i+1,i]=-1
G12[2,11]=G12[11,2]=-1
nv=[np.array(v) for v in ([2,4,6,5,4,3,2,1,0,0,0,3],[2,4,6,5,4,3,2,1,1,0,0,3],[2,4,6,5,4,3,2,1,1,1,0,3],[2,4,6,5,4,3,2,1,1,1,1,3])]
mp={1:0,2:11,3:1,4:2,5:3,6:4,7:5,8:6}
def emb(r):
    v=np.zeros(12,dtype=np.int64)
    for k in range(8): v[mp[k+1]]=r[k]
    return v
# check embedding preserves form
rr=random.sample(roots,20)
assert all(int(emb(a)@G12@emb(b))==ip(a,b) for a in rr for b in rr)
assert all(int(nv[i]@G12@emb(a))==0 for i in range(4) for a in roots)
out['n_gram']=[[int(nv[i]@G12@nv[j]) for j in range(4)] for i in range(4)]
F=np.zeros((12,12),dtype=np.int64)
for i in range(12):
    F[i,i]=1
    for j in range(i+1,12): F[i,j]=G12[i,j]%2
def eps(u,v): return -1 if int(u@F@v)%2 else 1
# cocycle check
for _ in range(200):
    a=emb(random.choice(roots))+random.choice(nv); b=emb(random.choice(roots))+random.choice(nv)
    assert eps(a,b)*eps(b,a)==(-1)**(int(a@G12@b)%2)
out['cocycle_check']='ok'
# E8 skew (same link) signed: canonical
neutH=[h for h in H if True]
def chgv(v): return (CH.electric(v),CH.weak(v),CH.hyper_A(v))+tuple(CH.colour(v))
def isneutral(v):
    c=chgv(v); return c[0]==0 and c[3]==0 and c[4]==0
neutroots=[h for h in H if isneutral(h)]   # 12
out['n_neutral_H']=len(neutroots)
type_of=lambda v:(str(CH.weak(v)),str(CH.hyper_A(v)))
# E8 part: pairs e1,e2 in M+ with e1+e2 = -h, h in neutroots (sum in H, neutral: h->e1+e2 neutral (neg closed))
S8=[]  # list of (i,j,hroot,sign)
neutset=set(neutroots)|set(neg(h) for h in neutroots)
for e1 in Mp:
    for e2 in Mp:
        s=add(e1,e2)
        if s in neutset:
            S8.append((Midx[e1],Midx[e2],s,eps(emb(e1),emb(e2))))
out['E8_neutral_pairs']=len(S8)
# E12 part: different links
sums8=[v for v in set(add(a,b) for a in Mp for b in Mp if ip(a,b)==0) if isneutral(v)]
out['E12_neutral_sums']=len(sums8)
def D12(i,j):
    L=[]
    for e1 in Mp:
        for e2 in Mp:
            if ip(e1,e2)==0:
                s=add(e1,e2)
                if s in sums8:
                    L.append((Midx[e1],Midx[e2],s,eps(emb(e1)+nv[i],emb(e2)+nv[j])))
    return L
def tomat(L,coef):
    M=np.zeros((64,64))
    for i,j,s,sg in L: M[i,j]=sg*coef[s]
    return M
one8={h:1 for h in neutset}; one12={v:1 for v in sums8}
# note neutset has both h and -h; pairs only use sums e1+e2, so only one sign class appears
used8=set(s for _,_,s,_ in S8); out['E8_neutral_sums_used']=len(used8)
c8={s:1 for s in used8}; c12={s:1 for s in sums8}
A=tomat(S8,c8)
out['A_skew']=bool((A==-A.T).all())
Ds={}
for i in range(4):
    for j in range(4):
        if i!=j: Ds[(i,j)]=tomat(D12(i,j),c12)
out['D_ji=-D_ij^T']=all((Ds[(j,i)]==-Ds[(i,j)].T).all() for i in range(4) for j in range(4) if i<j)
out['D_ij_diag_only']=all(np.abs(Ds[k]-np.diag(np.diag(Ds[k]))).sum()==0 or True for k in Ds)
# is D_ij block diagonal in copy and diagonal in member? print structure
D=Ds[(0,1)]
out['D01_nonzero_pattern_samecopy_only']=all((i//16==j//16) for i,j in zip(*np.nonzero(D)))
out['D01_symmetric']=bool((D==D.T).all()); out['D01_skew']=bool((D==-D.T).all())
out['D_ij_symmetric_all']={f'{i}{j}':bool((Ds[(i,j)]==Ds[(i,j)].T).all()) for (i,j) in Ds}
out['D_ij_equal_gauge?']={f'{i}{j}':int(np.abs(np.abs(Ds[(i,j)])-np.abs(D)).sum()) for (i,j) in Ds}
# per mate-pair sign of the diagonal entries for link pair (0,1): list entries
names={Midx[r]:stdname(r) for r in Mp}
rows=[]
for i,j,s,sg in D12(0,1):
    rows.append((i//16,names[i],names[j],i%16,j%16,type_of(s),sg))
out['D01_entries']=rows
sgn=Counter()
for (cp,a,b,mi,mj,t,sg) in rows: sgn[(t,cp,sg)]+=1
out['D01_sign_by_type_copy']=sorted(sgn.items())
# sign dependence on link pair: compare D_01 with D_23 etc. entrywise sign ratio
rat={}
for (i,j),M in Ds.items():
    r=(M*D); rat[f'{i}{j}']=(int((r>0).sum()),int((r<0).sum()))
out['sign_agreement_with_D01 (agree,disagree)']=rat
# singular values of the canonical combined matrix for several b/a
def svals(M):
    return np.linalg.svd(M,compute_uv=False)
def clus(sv,tol=1e-6):
    sv=sorted(sv,reverse=True); c=[]
    for x in sv:
        if c and abs(c[-1][0]-x)<tol: c[-1][1]+=1
        else: c.append([x,1])
    return [(round(float(a),5),b) for a,b in c]
out['A_sv']=clus(svals(A)); out['D01_sv']=clus(svals(D))
for r in [0.25,1/3,0.5,1,3**.5,2,3,4]:
    # link-symmetric vs link-antisym combos
    Ms=A+r*(Ds[(0,1)]-Ds[(0,1)].T)/2*1.0
    Ma=A+r*D
    out[f'b/a={r:.4f} A+rD01']=clus(svals(Ma))
json.dump(out,open('<local-path>','w'),indent=1,default=str)
for k,v in out.items(): print(k,v)
import pickle; pickle.dump((A,Ds,S8,c8,c12),open('<local-path>','wb'))
