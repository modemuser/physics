import sys, json, itertools, numpy as np
from fractions import Fraction
sys.path.insert(0,'<local-path>')
import importlib
# E8 roots (same as lib61, no run1657 import)
R=[]
for i in range(8):
    for j in range(i+1,8):
        for a in (1,-1):
            for b in (1,-1):
                v=[0]*8; v[i]=a; v[j]=b; R.append(v)
for s in itertools.product((1,-1),repeat=8):
    if s.count(-1)%2==0: R.append([x/2 for x in s])
E8=np.array(R,float)
# simple roots (Bourbaki, D8 coords)
al=np.array([[.5,-.5,-.5,-.5,-.5,-.5,-.5,.5],[1,1,0,0,0,0,0,0],[-1,1,0,0,0,0,0,0],[0,-1,1,0,0,0,0,0],[0,0,-1,1,0,0,0,0],[0,0,0,-1,1,0,0,0],[0,0,0,0,-1,1,0,0],[0,0,0,0,0,-1,1,0]],float)
assert abs(np.linalg.det(al@al.T)-1)<1e-9
M=np.rint(E8@al.T).astype(np.int64)   # (e.alpha_i), integer 240x8
assert np.abs(E8@al.T-M).max()<1e-12
half=[i for i in range(240) if tuple(E8[i])>tuple(-E8[i])][:120]   # one of each +- pair
Mh=M[half]
out={}
for N in (2,3,4,5,6,7):
    tab=np.cos(2*np.pi*np.arange(N)/N)
    vals={}
    first=np.array(list(itertools.product(range(N),repeat=2)))
    rest=np.array(list(itertools.product(range(N),repeat=6)),dtype=np.int64)
    tot=0
    for f in first:
        n=np.concatenate([np.tile(f,(len(rest),1)),rest],1)
        idx=(n@Mh.T)%N
        th=2*tab[idx].sum(1)/240
        r=np.round(th,9); u,c=np.unique(r,return_counts=True)
        for a,b in zip(u,c): vals[a]=vals.get(a,0)+int(b)
        tot+=len(n)
    ks=sorted(vals,reverse=True)
    rows=[]
    for a in ks:
        fr=None
        if N in (2,3,4,6): fr=str(Fraction(a).limit_denominator(5000))
        rows.append(dict(Theta=a,exact=fr,mult=vals[a],mu=float(np.arccos(np.clip(a,-1,1))),two_sin_half=float(2*np.sin(np.arccos(np.clip(a,-1,1))/2))))
    out[N]=dict(classes=tot,n_values=len(ks),sum_Theta=float(sum(a*vals[a] for a in ks)),n_zero=int(sum(vals[a] for a in ks if abs(a)<1e-8)),n_negative=int(sum(vals[a] for a in ks if a<-1e-8)),min=float(ks[-1]),rows=rows)
    print(N,tot,len(ks),out[N]['n_zero'],out[N]['n_negative'],out[N]['min'],flush=True)
json.dump(out,open('<local-path>','w'),indent=1)
