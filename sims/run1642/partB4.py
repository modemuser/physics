import numpy as np, itertools, json, sys, time
from math import gcd
G=np.eye(4,dtype=np.int64)-np.ones((4,4),dtype=np.int64)
refs=[];seen=set()
for v in itertools.product(range(-3,4),repeat=4):
    if not any(v): continue
    g=0
    for x in v: g=gcd(g,abs(x))
    if g!=1: continue
    n=int(np.array(v)@G@np.array(v))
    if abs(n)==2:
        if tuple(-x for x in v) in seen: continue
        seen.add(v); refs.append((np.array(v,dtype=np.int64),n))
V=np.array([r[0] for r in refs]); S=np.array([1 if r[1]==2 else -1 for r in refs]); VG=V@G
OFF=1<<20
def enc(X):
    Y=X[:,:3]+OFF
    assert Y.min()>=0 and Y.max()<(1<<21),(X.min(),X.max())
    return (Y[:,0]<<42)|(Y[:,1]<<21)|Y[:,2]
def dec(K):
    X=np.zeros((len(K),4),dtype=np.int64)
    X[:,0]=((K>>42)&0x1fffff)-OFF; X[:,1]=((K>>21)&0x1fffff)-OFF; X[:,2]=(K&0x1fffff)-OFF
    s=X[:,:3].sum(1); S2=(X[:,:3]**2).sum(1)
    with np.errstate(divide='ignore',invalid='ignore'):
        k4=np.where(s!=0,(S2-s*s)//np.where(s!=0,2*s,1),1)
    X[:,3]=k4
    return X
# first check that the decode is exact up to depth 3 vs full vectors
maxdepth=int(sys.argv[1])
X=np.eye(4,dtype=np.int64)
allk=np.sort(enc(X)); front=X
def stats(d,allk,front):
    A=dec(allk); T=np.abs(A.sum(1)); Tf=np.abs(front.sum(1))
    return {'depth':d,'N':int(len(allk)),'new':int(len(front)),'maxT':int(T.max()),'maxT_new':int(Tf.max()),'medianT_new':float(np.median(Tf)),'maxabs_k':int(np.abs(A).max())}
rows=[stats(0,allk,front)]
for d in range(1,maxdepth+1):
    t0=time.time(); newparts=[]; tot=0
    CH=10000
    for i in range(0,len(front),CH):
        B=front[i:i+CH]
        c=B@VG.T
        Y=(B[:,None,:]-(S[None,:]*c)[:,:,None]*V[None,:,:]).reshape(-1,4)
        K=np.unique(enc(Y))
        idx=np.searchsorted(allk,K); idx[idx>=len(allk)]=len(allk)-1
        K=K[allk[idx]!=K]
        newparts.append(K); tot+=len(K)
        if tot>60_000_000:
            newparts=[np.unique(np.concatenate(newparts))]; tot=len(newparts[0])
    K=np.unique(np.concatenate(newparts)); del newparts
    front=dec(K)
    allk=np.sort(np.concatenate([allk,K])); del K
    rows.append(stats(d,allk,front)); rows[-1]['secs']=round(time.time()-t0,1); print(rows[-1],flush=True)
A=dec(allk); T=np.abs(A.sum(1))
cum=[(Tc,int((T<=Tc).sum())) for Tc in [2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152]]
print("cum",cum)
# the cumulative count restricted to final depth only (new at last depth) vs T
Tn=np.abs(front.sum(1)); 
print("last-depth new: T quantiles",np.percentile(Tn,[1,10,50,90,99]).tolist())
json.dump({'rows':rows,'cumN_T':cum},open('<local-path>','w'),indent=1)
