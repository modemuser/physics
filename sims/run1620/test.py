import sys, io, itertools
sys.argv=['x','0']
_oo=sys.stdout; sys.stdout=io.StringIO()
exec(open('<local-path>').read().split("TMAX=")[0])
sys.stdout=_oo
print("norm-14 E8 orbits (dominant e, orbit size):",DOM[14])
g=[[0,1,0,0],[1,9,6,12],[0,3,3,4],[0,-3,-2,-3]]
import numpy as np
def gk(k): return tuple(sum(g[i][j]*k[j] for j in range(4)) for i in range(4))
for name,k in (("n_1",(1,0,0,0)),("n_2",(0,1,0,0)),("n_3",(0,0,1,0)),("n_1+n_2",(1,1,0,0)),("n_2+n_3",(0,1,1,0)),("w",(1,1,1,1))):
    k2=gk(k)
    Rs=sum(1 for r in R if is_root(Mvec(k2)+r) is True)  # e = E8 roots: v=m+e has norm 2 only if m null
    print(name,"->",k2,"t=",sum(k2),"Q_M",sum(x*x for x in k2)-sum(k2)**2,"; E8 roots e with g m + e a real root:",Rs,"of 240")
