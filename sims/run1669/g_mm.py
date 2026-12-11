import numpy as np, json, math
from scipy.special import gamma
from scipy.optimize import brentq
f=lambda d: 0.5*gamma(d+1)*gamma(d/2)/gamma(1.5*d)
out={'minkowski_fraction':{str(d):f(d) for d in (2,3,4,5)}}
d_for_1_8=brentq(lambda d:f(d)-0.125,2.0,6.0); out['d_with_fraction_1/8']=d_for_1_8
print(out, d_for_1_8)
# (a) link-reachability = product order on N^4, box [0,m]^4
a={}
for m in (3,5,10,20,50,100,1000):
    N=(m+1)**4; ordered=((m+1)*(m+2)//2)**4-N   # strict ordered pairs x<y (x != y)
    a[m]=ordered/(N*(N-1)/2)
out['product_order_fraction']=a; print(a)
# (b) light-cone order of the same lattice (Gram 1-J), diamond [0,(m,m,m,m)], pairs sampled
rng=np.random.default_rng(3)
def e2(z): 
    s=z.sum(-1); q=(z*z).sum(-1); return (s*s-q)/2
def cone(z):  # future timelike or null (or zero): e2>=0 and sum>=0
    return (e2(z)>=0)&(z.sum(-1)>=0)
b={}
for m in (6,12,20):
    rng_=np.arange(-m,2*m+1)
    P=np.stack(np.meshgrid(rng_,rng_,rng_,rng_,indexing='ij'),-1).reshape(-1,4)
    y=np.array([m]*4)
    ok=cone(P)&cone(y-P)
    D=P[ok]; N=len(D)
    ns=400000
    i=rng.integers(0,N,ns); j=rng.integers(0,N,ns); keep=i!=j
    z=D[j[keep]]-D[i[keep]]
    rel=cone(z)|cone(-z)
    r=rel.mean()
    # in-link-cone (N^4) comparable
    relp=((z>=0).all(1)|(z<=0).all(1)).mean()
    # points of diamond not in N^4 box
    b[m]=dict(N=int(N),frac_lightcone=float(r),frac_link_order=float(relp),stderr=float(np.sqrt(r*(1-r)/keep.sum())),share_of_diamond_points_with_a_negative_coordinate=float((D<0).any(1).mean()))
    print(m,b[m])
out['lightcone_order_sampled']=b
json.dump(out,open('results_g.json','w'),indent=1)
