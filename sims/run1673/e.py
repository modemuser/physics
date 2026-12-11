import pickle, itertools, json, numpy as np
from collections import Counter
res=pickle.load(open('blocks.pkl','rb'))
out={}
keys=list(res.keys())
def sv(M): return np.sort(np.linalg.svd(M,compute_uv=False))[::-1]
def koide(m):
    m=np.array(m,float); return float(m.sum()/np.sqrt(m).sum()**2)
def clus(s,tol=1e-6):
    c=[]
    for x in s:
        if c and abs(c[-1][0]-x)<tol: c[-1][1]+=1
        else: c.append([round(float(x),5),1])
    return tuple((a,b) for a,b in c)
# per-block canonical spectra, all 8 blocks, combined at r
out['canonical blocks: u and nu blocks identical matrices, d and e identical']={
 'uL-uc==nuc-nuL A':bool((res[(3,14)][0]==res[(7,11)][0]).all() if (3,14) in res and (7,11) in res else None),}
names={0:'dL-dc',1:'dc-dL',2:'uc-uL',3:'uL-uc',4:'dL-dc',5:'eL-ec',7:'nuc-nuL',9:'uc-uL'}
A_by={k:res[k][0].astype(float) for k in keys}
# group blocks by A-matrix identity up to nothing
grp={}
for k in keys:
    grp.setdefault(A_by[k].tobytes(),[]).append(k)
out['blocks with identical E8 copy matrix']=[[(k,names.get(k[0],k[0])) for k in g] for g in grp.values()]
# 3x3 node-6 block, all sign patterns, r grid
pairs3=[(0,1),(0,2),(1,2)]
A=A_by[keys[0]]
rs=np.linspace(0,10,201)
Qmax=0;Qmin=9;recs=[]
spec_classes=Counter()
for c in itertools.product([1,-1],repeat=3):
    cs=np.ones((3,3))
    for (a,b),s in zip(pairs3,c): cs[a,b]=cs[b,a]=s
    for cp in itertools.product([1,-1],repeat=3):
        qs=[];
        for r in rs:
            M=A[:3,:3]*cs+r*np.diag(cp)
            s=sv(M); 
            if s.min()>1e-9: qs.append(koide(s))
            else: qs.append(koide(s))
        Qmax=max(Qmax,max(qs)); Qmin=min(Qmin,min(qs))
        # spectrum at r=1
        s1=sv(A[:3,:3]*cs+1.0*np.diag(cp)); spec_classes[clus(s1)]+=1
out['3x3 all 64 sign patterns, r in [0,10]: Q min,max']=(Qmin,Qmax)
out['3x3 spectra at r=1 over 64 sign patterns']=sorted(spec_classes.items(),key=lambda x:-x[1])
# free magnitudes: diag (d1,d2,d3) arbitrary real, E8 part fixed (a=1): Q range, and where Q>0.5
import random; random.seed(11)
qs=[];
for _ in range(100000):
    d=[random.uniform(-5,5) for _ in range(3)]
    s=sv(A[:3,:3]+np.diag(d)); qs.append(koide(s))
out['3x3 free diag d in[-5,5]^3 (E8 skew fixed a=1): Q min,max']=(min(qs),max(qs))
# scale of skew free too: M=a C + diag, a in [0,5]
qs=[]
for _ in range(100000):
    d=[random.uniform(-5,5) for _ in range(3)]; a=random.uniform(0,5)
    s=sv(a*A[:3,:3]+np.diag(d)); qs.append(koide(s))
out['3x3 free diag and free a: Q min,max']=(min(qs),max(qs)); 
# general real 3x3 M = Phi sym + Psi skew (full 4x4 of 4(x)4 restricted): Q range
qs=[]
for _ in range(100000):
    S=np.random.randn(3,3); S=S+S.T; K=np.random.randn(3,3); K=K-K.T
    s=sv(S+K); qs.append(koide(s))
out['3x3 FULL generic real sym+skew: Q min,max']=(min(qs),max(qs))
qs=[]
for _ in range(100000):
    X=np.random.randn(3,3); s=sv(X); qs.append(koide(s))
out['3x3 generic real matrix Q min,max']=(min(qs),max(qs))
# exact: Z3 invariant d=(x,x,x): s=sqrt(x^2+3a^2) twice and |x|: Q(x/s)
import sympy as sp
r=sp.symbols('r',positive=True)
Qz=(r**2+2)/(r+2)**2   # r=sqrt(x/s) not; define t=x/s  masses (x,s,s): Q=(t+2)/(sqrt(t)+2)^2
t=sp.symbols('t',positive=True)
Qz=(t+2)/(sp.sqrt(t)+2)**2
out['Z3-symmetric 3x3: Q(t=x/s) at t=0,1; solution of Q=2/3']=(float(Qz.subs(t,0)),float(Qz.subs(t,1)),[float(z) for z in sp.nroots(sp.numer(sp.together(Qz-sp.Rational(2,3)).subs(t,sp.Symbol('u')**2)))] if False else 'sqrt(t)=4+3sqrt2=8.243 -> t=67.9>1: outside the allowed range t<=1')
# 4x4 canonical-gauge patterns at r=1: Koide of the three nonzero and of the three largest/smallest
A4=A_by[keys[0]]
cl4=Counter()
pairs=[(a,b) for a in range(4) for b in range(a+1,4)]
Qs=[]
for c in itertools.product([1,-1],repeat=6):
    cs=np.ones((4,4))
    for (a,b),s in zip(pairs,c): cs[a,b]=cs[b,a]=s
    for cp in itertools.product([1,-1],repeat=4):
        s=sv(A4*cs+np.diag(cp))
        nz=[x for x in s if x>1e-9]
        if len(nz)==3 and len(set(round(x,5) for x in nz))==3: Qs.append(koide(nz))
        cl4[(len(nz))]+=1
out['4x4 r=1 sign patterns: number of nonzero sv histogram']=sorted(cl4.items())
out['4x4 r=1: patterns with 3 distinct nonzero + one zero: count, Q values (distinct)']=(len(Qs),sorted(set(round(q,5) for q in Qs)))
json.dump(out,open('e_results.json','w'),indent=1,default=str)
for k,v in out.items(): print(k,v)
