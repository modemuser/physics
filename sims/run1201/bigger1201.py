# Run 1201, larger balls: steady signal of size one on one outer link, at the pitches of the
# slowest leaks (and a coarse sweep). Largest size on any inner link.
import numpy as np, itertools, importlib.util, io, contextlib
spec=importlib.util.spec_from_file_location("s","sims/run1201/signal1201.py")
src=open("sims/run1201/signal1201.py").read().split('pts=')[0]; ns={}; exec(src,ns)
build=ns['build']; D=ns['D']
src2=open("sims/run1201/signal1201.py").read(); i=src2.index("def reach"); j=src2.index("th=np.linspace(0,2*np.pi,2001)"); exec(src2[i:j],ns); reach=ns['reach']
pts=[p for p in itertools.product(range(-7,8),repeat=3) if len({abs(c)%2 for c in p})==1]
for R2 in [19,24,27,35,44]:
    cells=[p for p in pts if sum(c*c for c in p)<=R2]
    M,B,Co,Do,m,Q=build(cells); U=reach(cells); Mu=U.T@M@U; Bu=U.T@B
    lam,V=np.linalg.eig(Mu); W=np.linalg.solve(V,Bu); UV=U@V
    slow=lam[np.abs(lam)>0.9]; pit=np.concatenate([np.angle(slow),np.linspace(0,2*np.pi,241)])
    best=0; tot=0
    for t in pit:
        G=UV@((1/(np.exp(1j*t)-lam))[:,None]*W)          # inner amounts by outer link driven
        best=max(best,np.abs(G).max()); tot=max(tot,(np.abs(G)**2).sum(0).max())
    print("ball of %3d places, Q = %3d: slowest leak %.4f a tick ; largest size on an inner link %.4f ; squares inside per unit signal %.1f"%(len(cells),Q,np.abs(lam).max(),best,tot),flush=True)
