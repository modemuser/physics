from base import *
import time
def bareiss(M):
    M=[list(map(int,r)) for r in M]; n=len(M); sign=1; prev=1
    for k in range(n-1):
        if M[k][k]==0:
            for i in range(k+1,n):
                if M[i][k]!=0: M[k],M[i]=M[i],M[k]; sign=-sign; break
            else: return 0
        for i in range(k+1,n):
            for j in range(k+1,n):
                M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//prev
        prev=M[k][k]
    return sign*M[n-1][n-1]
def vpk(k):
    X=np.array([ORB[j%30] for j in range(k)])
    N=(X.T@X).astype(object)
    return bareiss((Cc.astype(object)@N))
Vp={k:vpk(k) for k in range(8,301)}
print([Vp[k] for k in range(8,31)])
json.dump({str(k):v for k,v in Vp.items()},open("vp300.json","w"))
# A1 minors
t=time.time()
dist={}
import itertools
maxm={}
sumsq={k:0 for k in range(8,31)}
from collections import Counter
cnt={k:Counter() for k in range(8,31)}
for n in range(8,31):   # subsets whose largest index is n-1
    idx=np.array(list(itertools.combinations(range(n-1),7)),dtype=np.int64)
    sub=np.concatenate([idx,np.full((len(idx),1),n-1)],axis=1)
    mats=ORB[sub]    # (m,8,8)
    d=np.rint(np.linalg.det(mats.astype(float))).astype(np.int64)
    # sanity: det float exact if small
    c=Counter(np.abs(d).tolist())
    for k in range(n,31): cnt[k].update(c)
    print(n,len(idx),dict(sorted(c.items())),time.time()-t,flush=True)
res={}
for k in range(8,31):
    ss=sum(v*v*c for v,c in cnt[k].items())
    res[k]=(dict(sorted(cnt[k].items())),ss)
    print(k,"Vp",Vp[k],"sumsq",ss,"OK" if ss==Vp[k] else "MISMATCH",dict(sorted(cnt[k].items())))
json.dump({str(k):[{str(a):b for a,b in v[0].items()},v[1]] for k,v in res.items()},open("A1.json","w"))
