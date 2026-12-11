import pickle, itertools, json, numpy as np
from collections import Counter
res=pickle.load(open('blocks.pkl','rb'))
out={}
keys=list(res.keys())
# which blocks are of type u (T3,Y=(1/2,-1/2)) : uL-uc,uc-uL,nuL-nuc ; d-type: dL,dc,eL,ec
Ablk={k:res[k][0].astype(float) for k in keys}; Dblk={k:res[k][1].astype(float) for k in keys}
def sv(M): return np.sort(np.linalg.svd(M,compute_uv=False))[::-1]
def clus(s,tol=1e-6):
    c=[]
    for x in s:
        if c and abs(c[-1][0]-x)<tol: c[-1][1]+=1
        else: c.append([round(float(x),5),1])
    return tuple((a,b) for a,b in c)
# gauge: all 8 blocks equivalent? canonical sv for the E8 part
out['E8 part sv per block (canonical)']=sorted(set(clus(sv(Ablk[k])) for k in keys))
# sign patterns
pairs=[(a,b) for a in range(4) for b in range(a+1,4)]
def Mpat(A,D,c,cp,r):
    cs=np.ones((4,4))
    for (a,b),s in zip(pairs,c): cs[a,b]=cs[b,a]=s
    return A*cs + r*D*np.diag(cp)   # D is diag(+-1) per block, cp the vev sign per copy
types={}
import sys
# identify type per block by the D sign (-1 diag -> d-type? from c.py: dL-dc -1, uL-uc +1)
for k in keys: types[k]='x'
Dsign={k:Dblk[k][0,0] for k in keys}
out['D sign by block']={str(k):float(Dsign[k]) for k in keys}
def enum(k,r):
    A=Ablk[k]; D=Dblk[k]; S=Counter(); ex={}
    for c in itertools.product([1,-1],repeat=6):
        for cp in itertools.product([1,-1],repeat=4):
            M=Mpat(A,D,c,cp,r); s=clus(sv(M)); S[s]+=1; ex.setdefault(s,(c,cp))
    return S
for r in [1.0,3**.5,3.0,1/3]:
    S=enum(keys[0],r)
    out[f'r={r:.4f} block {keys[0]} distinct spectra']=[(s,n) for s,n in sorted(S.items(),key=lambda x:-x[1])][:40]
    out[f'r={r:.4f} number of distinct spectra']=len(S)
    # max number of distinct singular values
    out[f'r={r:.4f} max distinct sv']=max(len(s) for s in S)
    out[f'r={r:.4f} distinct sv count histogram']=sorted(Counter(len(s) for s in S for _ in range(S[s])).items())
# canonical C (all +) with diag(d) general: three-distinct masses condition
A=Ablk[keys[0]]
def spec(d,a=1.0): return sv(a*A+np.diag(d))
out['equal diag x: sv']={x:clus(spec([x]*4)) for x in [0,0.5,1,2]}
# Z3-type vev d=(x,x,x,y)
out['Z3 diag (x,x,x,y) sv']={f'{x},{y}':clus(spec([x,x,x,y])) for x in [0.5,1,2] for y in [0,1,-1,3]}
# single weight vev (phi,0,0,0), (phi,phi,0,0)
out['rank1 diag (1,0,0,0)']=clus(spec([1,0,0,0])); out['rank2 diag (1,1,0,0)']=clus(spec([1,1,0,0])); out['(1,1,1,0)']=clus(spec([1,1,1,0]))
out['(1,1,-1,-1)']=clus(spec([1,1,-1,-1])); out['(1,1,1,-1)']=clus(spec([1,1,1,-1])); out['(1,-1,0,0)']=clus(spec([1,-1,0,0]))
# analytic: MM^T = 3a^2 + D^2 + a[C,D]; check generic distinct
# 3x3 block (copies 1-3) under node-6 selection
A3=A[:3,:3]
out['3x3 E8 block sv']=clus(sv(A3))
def koide(m): m=np.array(m); return float(m.sum()/np.sqrt(m).sum()**2)
curve=[]
for x in np.linspace(0,3,31):
    s=sv(A3+x*np.eye(3)); curve.append((round(float(x),2),[round(float(t),4) for t in s],round(koide(s),5)))
out['Q curve 3x3 (A3+x I): (x, sv, Q)']=curve
# what sets Q=2/3 for general: random diag
import random
random.seed(3)
best=[]
for _ in range(20000):
    d=[random.uniform(-3,3) for _ in range(3)]; s=sv(A3+np.diag(d)); best.append((abs(koide(s)-2/3),d,s))
best.sort(key=lambda t:t[0])
out['3x3 random diag: how often Q within 0.01 of 2/3']=sum(1 for b in best if b[0]<0.01)
out['3x3 random diag: Q range']=(min(koide(b[2]) for b in best),max(koide(b[2]) for b in best))
# 4x4: Z3 symmetric spectrum analytic check with Z3-invariant C? the canonical C not cyclic; find if any signed pattern of cs is Z3-compatible
pickle.dump(out,open('d_out.pkl','wb'))
json.dump(out,open('d_results.json','w'),indent=1,default=str)
for k,v in out.items(): print(k,v if len(str(v))<1500 else str(v)[:1500])
