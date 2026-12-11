import numpy as np, itertools, json, sys, time
from math import log
G=np.eye(4,dtype=np.int64)-np.ones((4,4),dtype=np.int64)
def Qm(v): return int(v@G@v)
refs=[]
seen=set()
for v in itertools.product(range(-3,4),repeat=4):
    if not any(v): continue
    from math import gcd
    g=0
    for x in v: g=gcd(g,abs(x))
    if g!=1: continue
    n=Qm(np.array(v))
    if abs(n)==2:
        w=tuple(-x for x in v)
        if w in seen: continue
        seen.add(v); refs.append((np.array(v,dtype=np.int64),n))
print("reflections (pairs +-v):",len(refs),[n for _,n in refs].count(2),[n for _,n in refs].count(-2))
V=np.array([r[0] for r in refs]); S=np.array([1 if r[1]==2 else -1 for r in refs])  # x -> x - S*(vGx) v
VG=V@G   # rows v^T G
OFF=1<<15
def enc(X): 
    Y=X+OFF
    assert Y.min()>=0 and Y.max()<(1<<16),(X.min(),X.max())
    return (Y[:,0]<<48)|(Y[:,1]<<32)|(Y[:,2]<<16)|Y[:,3]
def dec(K):
    return np.stack([((K>>48)&0xffff)-OFF,((K>>32)&0xffff)-OFF,((K>>16)&0xffff)-OFF,(K&0xffff)-OFF],axis=1)
X=np.eye(4,dtype=np.int64)
allk=np.sort(enc(X)); front=X
maxdepth=int(sys.argv[1]) if len(sys.argv)>1 else 3
rows=[]
def stats(d,allk,front):
    A=dec(allk); T=np.abs(A.sum(1)); F=front; Tf=np.abs(F.sum(1))
    return {'depth':d,'N':int(len(allk)),'new':int(len(front)),'maxT':int(T.max()),'maxT_new':int(Tf.max()),'maxabs_k':int(np.abs(A).max()),
            'medianT_new':float(np.median(Tf))}
rows.append(stats(0,allk,front)); print(rows[-1])
Ts=[]  # cumulative N(|t|<=T) checks
for d in range(1,maxdepth+1):
    t0=time.time()
    newparts=[]
    CH=20000
    for i in range(0,len(front),CH):
        B=front[i:i+CH]                    # (b,4)
        c=B@VG.T                           # (b,R) = v^T G x
        Y=B[:,None,:]-(S[None,:]*c)[:,:,None]*V[None,:,:]   # (b,R,4)
        Y=Y.reshape(-1,4)
        K=np.unique(enc(Y))
        # drop those already seen
        idx=np.searchsorted(allk,K); idx[idx>=len(allk)]=len(allk)-1
        K=K[allk[idx]!=K]
        newparts.append(K)
        if sum(len(p) for p in newparts)>40_000_000:
            newparts=[np.unique(np.concatenate(newparts))]
    K=np.unique(np.concatenate(newparts))
    front=dec(K)
    allk=np.sort(np.concatenate([allk,K]))
    rows.append(stats(d,allk,front)); rows[-1]['secs']=round(time.time()-t0,1); print(rows[-1],flush=True)
# N vs T on the final set (cumulative), per depth stats of T distribution
A=dec(allk); T=np.abs(A.sum(1))
cum=[]
for Tc in [2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768]:
    cum.append((Tc,int((T<=Tc).sum())))
print("cumulative N(|t|<=T) over the whole orbit to depth",maxdepth,cum)
json.dump({'reflections':len(refs),'rows':rows,'cumN_T':cum,'maxdepth':maxdepth},open('<local-path>'%maxdepth,'w'),indent=1)
