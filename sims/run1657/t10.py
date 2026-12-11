from lib2 import *
import itertools
X1=swapW(T1); X2=swapW(T2)
def invertible_dim(As,Bs,conj=False):
    N,s=nullspace(As,Bs,conj,tol=1e-7)
    if not N: return 0,False
    rng=np.random.default_rng(5); c=rng.normal(size=len(N))+1j*rng.normal(size=len(N))
    Xr=sum(ci*n for ci,n in zip(c,N)); sv=np.linalg.svd(Xr,compute_uv=False)
    return len(N), sv.min()>1e-6
rng=np.random.default_rng(11)
kk=[rng.uniform(-2.5,2.5,3) for _ in range(4)]
def table(Ufun,name):
    out={}
    # signed axis permutations
    for perm in itertools.permutations(range(3)):
        for sg in itertools.product([1,-1],repeat=3):
            g=np.zeros((3,3)); 
            for a in range(3): g[perm[a],a]=sg[a]   # (gk)_{perm[a]} = sg[a] k_a
            As=[Ufun(k) for k in kk]; Bs=[Ufun(g@k) for k in kk]
            d,inv=invertible_dim(As,Bs)
            out[(perm,sg)]=(d,inv)
    return out
import sys
m=0.3
res={}
for name,Uf in (('U0',U0),('Um(T1)',lambda k: Um(k,X1,m)),('Um(T2)',lambda k: Um(k,X2,m)),('VL',VL)):
    tb=table(Uf,name)
    good=[k_ for k_,(d,inv) in tb.items() if inv]
    print(name,'cubic ops (signed perms) with invertible linear intertwiner:',len(good),'of 48')
    print('   identity',tb[((0,1,2),(1,1,1))],' parity -1',tb[((0,1,2),(-1,-1,-1))],' cyclic',tb[((1,2,0),(1,1,1))])
    res[name]=len(good)
    # list of ops
    if name in ('U0','Um(T1)'):
        print('   ops:',[ (p,s) for (p,s) in good][:60])
