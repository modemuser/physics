# Run 1206: is there a bound on the size a steady signal of size one (on one outer link) has on
# one inner link of a box? Odd shapes on the lattice's eight links. Hidden fillings left out.
import numpy as np, itertools
src=open("sims/run1201/signal1201.py").read()
ns={}; exec(src.split('pts=')[0],ns); build=ns['build']
i=src.index("def reach"); j=src.index("th=np.linspace(0,2*np.pi,2001)"); exec(src[i:j],ns); reach=ns['reach']
rng=np.random.default_rng(1206)
pts=[p for p in itertools.product(range(-9,10),repeat=3) if len({abs(c)%2 for c in p})==1]
def best(cells):
    M,B,Co,Do,m,Q=build(cells)
    if m==0: return 0,0,Q,1
    U=reach(cells); Mu=U.T@M@U; Bu=U.T@B; lam,V=np.linalg.eig(Mu); W=np.linalg.solve(V,Bu); UV=U@V
    pit=np.concatenate([np.angle(lam[np.abs(lam)>0.8]),np.linspace(0,2*np.pi,181)]); b=0
    for t in pit:
        b=max(b,np.abs(UV@((1/(np.exp(1j*t)-lam))[:,None]*W)).max())
    return b,np.abs(lam).max(),Q,len(cells)
def grow(n):                      # random connected cluster
    S={(0,0,0)}
    while len(S)<n:
        x=list(S)[rng.integers(len(S))]; d=[(a,b,c) for a in (1,-1) for b in (1,-1) for c in (1,-1)][rng.integers(8)]
        S.add(tuple(np.add(x,d)))
    return list(S)
shapes={}
for L in [4,12,30]: shapes["row of %d"%L]=[(k,k,k) for k in range(L)]
shapes["zigzag of 30"]=[(k,k%2,k%2) for k in range(30)]
shapes["plate"]=[p for p in pts if abs(p[2])<=1 and abs(p[0])<=5 and abs(p[1])<=5]
shapes["shell"]=[p for p in pts if 12<=sum(c*c for c in p)<=27]
A=[p for p in pts if sum(c*c for c in p)<=12]; Bb=[tuple(np.add(p,(8,8,8))) for p in A]
shapes["two balls, neck"]=A+Bb+[(k,k,k) for k in range(3,6)]
shapes["ball with a tail"]=A+[(k,k,k) for k in range(3,14)]
for k in range(4): shapes["random cluster %d"%k]=grow(60)
print("%-18s %6s %6s %12s %22s"%("box","places","outer","slowest leak","largest on an inner link"))
tot=0
for name,cells in shapes.items():
    cells=list({tuple(c) for c in cells}); b,l,Q,n=best(cells); tot=max(tot,b)
    print("%-18s %6d %6d %12.4f %22.4f"%(name,n,Q,l,b),flush=True)
print("largest of all: %.4f"%tot)
print("\nat which pitch is the largest size? (turns a tick; 0 = at rest)")
def where(cells):
    M,B,Co,Do,m,Q=build(cells); U=reach(cells); Mu=U.T@M@U; Bu=U.T@B; lam,V=np.linalg.eig(Mu); W=np.linalg.solve(V,Bu); UV=U@V
    pit=np.concatenate([np.angle(lam[np.abs(lam)>0.8]),np.linspace(0,2*np.pi,361)]); r=[]
    for t in pit: r.append((np.abs(UV@((1/(np.exp(1j*t)-lam))[:,None]*W)).max(),(t%(2*np.pi))/(2*np.pi)))
    r.sort(); rest=[a for a,t in r if min(t,1-t)<1e-9][-1]; away=max(a for a,t in r if 0.02<t<0.48 or 0.52<t<0.98)
    return r[-1],rest,away
for name in ["row of 12","plate","random cluster 0","shell","two balls, neck"]:
    cells=list({tuple(c) for c in shapes[name]}); (b,t),rest,away=where(cells)
    print("  %-18s largest %.4f at pitch %.3f ; at rest %.4f ; largest away from rest and half a turn %.4f"%(name,b,t,rest,away))
print("rows at rest against (3L-2)/(3L+1):",[(L,round((3*L-2)/(3*L+1),4)) for L in (2,4,12,30)])
