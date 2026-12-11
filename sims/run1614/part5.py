import sys; sys.path.insert(0,'sims/run1614')
from run import *
import json
R={}
# T-invariant part of M_N
for N in (12,13):
    C,T = turn(N)
    Mm = Matrix.hstack(*nullints(C[:8,:]))
    d = Mm.shape[1]
    # largest subspace S of M with T^k S in M for all k in Z: intersect
    S = Mm
    for it in range(30):
        # vectors c with T S c in M: pairings with E8 vanish
        cond = C[:8,:]*T*S
        ns = cond.nullspace()
        if len(ns)==S.shape[1]: break
        S = S*Matrix.hstack(*ns) if ns else zeros(N,0)
        if S.shape[1]==0: break
    print("N",N,"largest T-forward-invariant subspace of M: dim", S.shape[1])
    # same for T^-1
    Ti = T.inv()
    S2 = Mm
    for it in range(30):
        cond = C[:8,:]*Ti*S2
        ns = cond.nullspace()
        if len(ns)==S2.shape[1]: break
        S2 = S2*Matrix.hstack(*ns) if ns else zeros(N,0)
        if S2.shape[1]==0: break
    print("  backward:", S2.shape[1])
    # E8 component of T n: (omega7 - omega8) norm
C8 = cartan(8); Ci = C8.inv()
e = Matrix([0]*6+[1,-1])
v = Ci*e
print("E8 vector eps with pairings (..,1,-1) at nodes 7,8: coords", list(v), "norm", (v.T*C8*v)[0])
# E12: char poly of T12
C,T12 = turn(12); print("T12 charpoly", sp.factor(T12.charpoly(x).as_expr()))
# rung table
rows=[]
for N,m in ((9,5),(13,8),(18,12),(25,18),(38,30)):
    C,T,cp,B = pocket(N,m)
    Bm = Matrix.hstack(*B)
    G = Bm.T*C*Bm
    d = G.shape[0]
    s = sig_num(G)
    ang = [sp.Rational(2*k,m) for k in range(1,m) if sp.gcd(k,m)==1 and k<=m//2]
    # zero nodes: coordinates identically zero
    zn = [i+1 for i in range(N) if all(Bm[i,j]==0 for j in range(d))]
    tm = (T.inv()*0) # placeholder
    # T^{m}: on V is I; T^{m/2}
    Tm = (Bm.T*C*Bm).inv()*(Bm.T*C*T*Bm)
    k = 1
    P = Tm
    while P != eye(d): P = P*Tm; k+=1
    ord_ = k
    half = (Tm**(ord_//2) == -eye(d)) if ord_%2==0 else None
    # pairing with E8
    rk = (C[:8,:]*Bm).rank()
    rows.append(dict(N=N,m=m,dim=d,det=int(G.det()),sig=s,zero_nodes=zn,order_T_on_V=ord_,T_half_is_minusI=half,angles_in_units_of_pi=[str(a) for a in ang],E8_pairing_rank=rk))
    print(rows[-1])
R['rungs']=rows
json.dump(R,open('sims/run1614/part5.json','w'),default=str,indent=1)
