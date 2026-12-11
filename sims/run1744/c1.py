import numpy as np, itertools, json
# E8 Cartan (Bourbaki): chain 1-3-4-5-6-7-8, 2 on 4
edges=[(1,3),(3,4),(4,5),(5,6),(6,7),(7,8),(2,4)]
C=2*np.eye(8,dtype=int)
for a,b in edges: C[a-1,b-1]=C[b-1,a-1]=-1
def refl(i,v): v=v.copy(); v[i]-= (C[i]@v); return v   # s_i(beta)=beta-<beta,a_i>a_i, coefficient vector
simple=[tuple(np.eye(8,dtype=int)[i]) for i in range(8)]
roots=set(simple); fr=list(simple)
while fr:
    nf=[]
    for r in fr:
        for i in range(8):
            s=tuple(refl(i,np.array(r)))
            if s not in roots: roots.add(s); nf.append(s)
    fr=nf
roots=sorted(roots); print("roots",len(roots))
R=np.array(roots)
F=[1,2,4,6]; G=[0,3,5,7]   # 0-based: F={2,3,5,7}, G={1,4,6,8}
def cox(v):
    v=np.array(v)
    for i in F: v=refl(i,v)
    for i in G: v=refl(i,v)
    return tuple(v)
cmap={r:cox(r) for r in roots}
seen=set(); orbits=[]
for r in roots:
    if r in seen: continue
    o=[r]; x=cmap[r]
    while x!=r: o.append(x); x=cmap[x]
    seen.update(o); orbits.append(o)
print("orbit sizes",sorted(len(o) for o in orbits))
orb_of_simple=[next(j for j,o in enumerate(orbits) if s in o) for s in simple]
print("orbit index of simple roots 1..8:",orb_of_simple)
ht=lambda r:sum(r)
def mus(x,full=True):
    """x: 8-vector, x_i = xi.alpha_i ; returns mu per orbit (ordered by simple root 1..8) and full-240 mu"""
    out=[]
    for a in range(8):
        o=np.array(orbits[orb_of_simple[a]]); th=np.mean(np.cos(o@x)); out.append(np.arccos(np.clip(th,-1,1)))
    th=np.mean(np.cos(R@x)); return np.array(out),np.arccos(np.clip(th,-1,1)),th
h=30
cands={}
cands["principal 2pi rho/30"]=2*np.pi/30*np.ones(8)
cands["principal 2pi rho/24"]=2*np.pi/24*np.ones(8)
cands["principal pi rho/30"]=np.pi/30*np.ones(8)
for i in range(8):
    x=np.zeros(8); x[i]=2*np.pi/30; cands["coweight %d, 2pi/30"%(i+1)]=x
for name,x in cands.items():
    m,mf,th=mus(x)
    print("%-26s full-240: Theta=%.5f mu=%.5f | orbit mu_a (node1..8): %s"%(name,th,mf,np.round(m,5)))
json.dump({k:[list(map(float,mus(x)[0])),float(mus(x)[1])] for k,x in cands.items()},open('c1_results.json','w'))
# small-xi check: mu_full -> |xi|/2 ; orbit mu -> R_a |xi| (ratios = Toda radii)
rng=np.random.default_rng(3)
# need |xi|: metric: |xi|^2 = x^T C^-1 x
Ci=np.linalg.inv(C)
x=1e-3*rng.normal(size=8); nx=np.sqrt(x@Ci@x)
m,mf,th=mus(x); print("small xi: mu_full/(|xi|/2)=%.5f ; orbit mu/|xi| :"%(mf/(nx/2)),np.round(m/nx,4)," ratio max/min %.4f"%(m.max()/m.min()))
# along principal direction scan for ratios
xs=np.linspace(0.001,0.5,500); best=[]
for t in xs:
    m,mf,th=mus(t*np.ones(8)); best.append(m.max()/max(m.min(),1e-12))
print("principal direction scan |x_i|=t in (0,0.5]: max over t of mu_max/mu_min = %.3g at t=%.4f"%(max(best),xs[int(np.argmax(best))]))
