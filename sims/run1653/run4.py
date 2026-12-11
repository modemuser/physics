import numpy as np, itertools, json, collections
from lib import *
exec(open('run2.py').read().split('# ---- variant (a)+(b)')[0])   # analyze, sig, helper defs
OUT={}
# ---- per-combo match of (of, ob) with L+ against V* closed form
def Fm(k,a): return expm(-0.5*k[a]*L[a])
def UO(k,order):
    M=np.eye(4)
    for a in order: M=Fm(k,a)@M
    return M
def th(k): return 0.5*np.arccos(np.prod(np.cos(np.asarray(k))))
def cmp(p,q):
    p=np.exp(1j*p); q=np.exp(1j*q); used=set(); m=0
    for x in p:
        d=[abs(x-y) if i not in used else 9 for i,y in enumerate(q)]; i=int(np.argmin(d)); used.add(i); m=max(m,d[i])
    return m
def cl(k):
    w=omnet(k); t=th(k); return np.array([0,np.pi,w,-w,t,-t,np.pi-t,-(np.pi-t)])
par=lambda p: (-1)**sum(1 for i in range(3) for j in range(i+1,3) if p[i]>p[j])
match=[];nomatch=[]
for of in perms:
    for ob in perms:
        mx=0
        for _ in range(6):
            k=rng.uniform(-3,3,3); mx=max(mx,cmp(phases(Rev@blk(UO(k,of),UO(k,ob))@S8),cl(k)))
        (match if mx<1e-9 else nomatch).append((''.join('xyz'[i] for i in of),''.join('xyz'[i] for i in ob),par(of)==par(ob)))
OUT['Lplus_match_Vstar_spectrum']=match; OUT['Lplus_nomatch_count']=len(nomatch)
print('match V* spectrum',len(match),'of 36'); print(match)
print('odd-parity pairs not matching:',[x for x in nomatch if not x[2]])
# ---- variant (c): keep D(k); coin = S8 with a left/right unit-quaternion multiplication
units=[]
for s in itertools.product([1,-1],repeat=1):
    pass
base=[np.array(v,float) for v in ([1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1])]
for b in base:
    for s in (1,-1): units.append(s*b)
for sg in itertools.product([1,-1],repeat=3): units.append(np.array([1,*sg])/2)
units=[u for u in units]; 
for sg in itertools.product([1,-1],repeat=3): units.append(-np.array([1,*sg])/2)
uniq=[]; 
for u in units:
    if not any(np.allclose(u,v) for v in uniq): uniq.append(u)
print('units',len(uniq))
OUT['n_units']=len(uniq)
Xs=[('L',i,Lm(u)) for i,u in enumerate(uniq)]+[('R',i,Rm(u)) for i,u in enumerate(uniq)]
def Dk(k): return D(np.asarray(k,float))
cnt=collections.defaultdict(list)
import time; t0=time.time()
# reduce: X on f and b; identity of block structure; both chosen from 48 -> 2304 ; 3 placements
for (kf,i,Xf),(kb,j,Xb) in itertools.product(Xs,Xs):
    X=blk(Xf,Xb)
    for place in ('XS','SX','XSXi'):
        K={'XS':X@S8,'SX':S8@X,'XSXi':X@S8@X.T}[place]
        Uf=lambda k,K=K: Rev@Dk(k)@K
        # quick filter: pair kept?
        r=analyze(Uf); r['desc']=(place,kf+str(i),kb+str(j))
        cnt[sig(r)].append(r['desc'])
print('time',time.time()-t0)
OUT['C']=[dict(signature=list(map(str,s)),count=len(v),examples=[str(x) for x in v[:5]]) for s,v in cnt.items()]
for s,v in sorted(cnt.items(),key=lambda x:-len(x[1])): print(len(v),s,v[:3])
json.dump(OUT,open('<local-path>','w'),indent=1,default=str)
