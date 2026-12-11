from stack import *
import time
t=time.time()
hs = hub_signs(); print("hub signs", hs, time.time()-t)
order, Wi, m, f = tick_data(hs)
print("order (0-based node indices, first applied first):", order)
print("f == <v,Tvec>:", all(f[i]==pair8(Tvec,R[i]) for i in range(N)))
print("one-tick frame steps counts:", sorted(Counter(m.tolist()).items()))
# phi: m_alpha = <alpha, phi>; solve
import numpy as np
from common import C8
X = np.array([[sum(R[i][a]*C8[a][b] for a in range(8)) for b in range(8)] for i in range(N)],float)  # alpha^T C
phi = np.linalg.lstsq(X, m.astype(float), rcond=None)[0]; print("phi (coeffs):", np.round(phi,6))
print("A commutes with P:", np.abs(A@Pmat-Pmat@A).max())
Wm = np.zeros((N,N)); 
for i in range(N): Wm[Wi[i],i]=1
print("W commutes with P:", np.abs(Wm@Pmat-Pmat@Wm).max(), " W commutes with A:", np.abs(Wm@A-A@Wm).max())
print("f(P a)==f(a) for all:", all(f[Pi[i]]==f[i] for i in range(N)))
for key in ('Su','Sd'):
    for rule in ('iia','iib'):
        c = solve(operator(rule,Wi,m,f,1.0), src_vec(key,True), at_one=True)
        up,dn,upo,dno = sides(c)
        print(key, rule, "z=1: up sides", np.round(up.real*10800,6), "opp", np.round(upo.real*10800,6), "| down", np.round(dn.real*10800,6), np.round(dno.real*10800,6))
