import numpy as np
from solver969 import Body
R=8
H=R+2
a=np.arange(-H,H+1); x,y,z=np.meshgrid(a,a,a,indexing="ij"); r2=x*x+y*y+z*z
log=lambda s: None
for name,m in [("r2<=R2",r2<=R*R),("r2<R2",r2<R*R),("r2<=R(R+1)",r2<=R*R+R),("r2<=(R+.5)^2",r2<=(R+.5)**2),("r2<(R-.5)^2",r2<(R-.5)**2)]:
    b=Body(m,0.5,log=log); b.solve(); b.refine_core()
    print(f"{name:14s} n={m.sum():5d} gap={b.w[H,H,H]:.4e} M={b.Q.sum()/np.pi:.3f}")
