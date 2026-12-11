from lib import *
import itertools, json
print("rho_15 = -rho_0 and all:", all(rho[k+15] == -rho[k] for k in range(25)))
print("c^15=-1:", (c**15) == -sp.eye(8), " c^30=1:", c**30 == sp.eye(8))
R8 = sp.Matrix([list(rho[i]) for i in range(8)])
print("det R8 (rows rho_0..7) =", R8.det(), " det C =", Cm.det())
A = Gk(15); print("det A =", A.det(), " det(C A) =", (Cm*A).det())
for k in (11,20,28,30): print("Vp",k,(Cm*Gk(k)).det())
def B(r): return Gk(r)
n = sp.symbols('n')
for r,f in ((5, n**3*(3*n+2)**3*(5*n+2)*(15*n+4)), (11, 5*(n+1)**4*(3*n+1)**2*(3*n+2)*(15*n+8)), (13, 27*(n+1)**6*(5*n+2)*(15*n+8))):
    p = sp.expand((Cm*(n*A+B(r))).det()); print(r, sp.expand(p-f)==0, sp.factor(p))
    for m in range(0,4): assert (Cm*Gk(15*m+r)).det() == f.subs(n,m) if 15*m+r>=0 else True
# 6435 minors
R = [list(rho[i]) for i in range(15)]
import numpy as np
Rn = np.array(R, dtype=float)
cnt = {0:0,1:0,-1:0,'other':0}
for S in itertools.combinations(range(15),8):
    d = int(round(np.linalg.det(Rn[list(S)])))
    if d in (0,1,-1): cnt[d]+=1
    else: cnt['other']+=1
print("minors", cnt)
print("rho 0..14:", [list(map(int,rho[i])) for i in range(15)])
