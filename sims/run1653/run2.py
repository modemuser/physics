import numpy as np, itertools, json, collections, time
from lib import *
OUT={}
rng=np.random.default_rng(7)
dirs=[np.array(n,float) for n in ([1,0,0],[1,1,0],[1,1,1],[1,2,3],[3,-1,2],[0,1,-2],[2,2,-1],[1,-4,1])]
dirs=[n/np.linalg.norm(n) for n in dirs]
Ks=[rng.uniform(-2,2,3) for _ in range(3)]
def pair_kept(Uf):
    m=0
    for k in Ks:
        w=omnet(k); ev=np.linalg.eigvals(Uf(k))
        m=max(m,min(abs(ev-np.exp(1j*w))),) ; m=max(m,min(abs(ev-np.exp(-1j*w))))
    return m
def nflat(Uf):
    a=np.angle(np.linalg.eigvals(Uf(Ks[0]))); b=np.angle(np.linalg.eigvals(Uf(Ks[1]))); used=set(); n=0
    for x in a:
        for j,y in enumerate(b):
            if j not in used and abs(np.exp(1j*x)-np.exp(1j*y))<1e-7: used.add(j); n+=1; break
    return n
def small(Uf):
    U0=Uf(np.zeros(3)); ev0=np.linalg.eigvals(U0)
    res=[];
    for e in (1e-3,2e-3):
        r=[]
        for n in dirs:
            ev=np.linalg.eigvals(Uf(e*n))
            d=np.array([min(abs(np.angle(x/ev0)))  for x in ev]); r.append(np.sort(d)[::-1])
        res.append(np.array(r))
    return res
def setdev(p,q):
    p=np.exp(1j*p); q=np.exp(1j*q); used=set(); m=0
    for x in p:
        d=[abs(x-y) if i not in used else 9 for i,y in enumerate(q)]; i=int(np.argmin(d)); used.add(i); m=max(m,d[i])
    return m
def analyze(Uf):
    r={}
    r['pair_dev']=pair_kept(Uf); r['pair']=bool(r['pair_dev']<1e-9)
    r['flat']=nflat(Uf)
    s1,s2=small(Uf)
    # linear: speed > 0.02 at e=1e-3 and ratio of 2e-3/1e-3 ~ 2
    lin=[];quad=0;zero=0
    sp=s1/1e-3
    ref=sp[3]  # direction (123)
    nlin=int((ref>0.02).sum()); r['n_lin']=nlin
    r['speeds_123']=[round(float(x),4) for x in ref[:nlin]]
    quad=int(((s2[3]>1e-9)&(sp[3]<=0.02)).sum()); r['n_quad_or_higher_moving']=quad
    r['n_zero_small']=int((s2[3]<1e-9).sum())
    if nlin:
        L_=sp[:,:nlin]; r['iso_dev']=float((L_.max(axis=0)-L_.min(axis=0)).max()) if all((row>0.02).sum()==nlin for row in sp) else 9.0
    else: r['iso_dev']=None
    # handedness: phases at k vs -k
    k=Ks[0]; a=np.sort(np.angle(np.linalg.eigvals(Uf(k)))); b=np.sort(np.angle(np.linalg.eigvals(Uf(-k))))
    r['odd_dev']=float(setdev(a,b))
    return r
def sig(r):
    return (r['pair'],r['flat'],r['n_lin'],tuple(sorted(r['speeds_123'])) if r['n_lin']<=8 else (),r['n_quad_or_higher_moving'],
            None if r['iso_dev'] is None else (r['iso_dev']<2e-3), r['odd_dev']<1e-7)
perms=list(itertools.permutations([0,1,2]))
def UG(k,order,kind):
    G=L if kind[0]=='L' else R; sgn=kind[1]
    M=np.eye(4)
    for a in order:
        # exp(i k S) with S^L = iL/2 -> exp(-kL/2); S^R=-iR/2 -> exp(+kR/2)
        th=sgn*k[a]/2
        M=expm(-th*G[a] if kind[0]=='L' else th*G[a])@M
    return M
# ---- variant (a)+(b)
rowsA=[]
for of in perms:
    for kind in itertools.product('LR',(1,-1)):
        for ob in perms:
            Uf=lambda k,of=of,kind=kind,ob=ob: Rev@blk(UG(np.asarray(k),of,('L',1)),UG(np.asarray(k),ob,kind))@S8
            r=analyze(Uf); r.update(of=''.join('xyz'[i] for i in of),back=kind[0]+('+' if kind[1]>0 else '-'),ob=''.join('xyz'[i] for i in ob))
            rowsA.append(r)
print('A done',len(rowsA))
# check the original probe is (xyz,L-,xyz)
cnt=collections.defaultdict(list)
for r in rowsA: cnt[sig(r)].append((r['of'],r['back'],r['ob']))
OUT['A']=[dict(signature=list(map(str,s)),count=len(v),examples=v[:6]) for s,v in cnt.items()]
for s,v in sorted(cnt.items(),key=lambda x:-len(x[1])): print(len(v),s,v[:3])
json.dump(OUT,open('<local-path>','w'),indent=1,default=str)
