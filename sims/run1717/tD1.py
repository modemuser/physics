from lib17 import *
import json
rng=np.random.default_rng(61)
def theta1(k,hops,delta):   # first third of IIa: S_{n1} G_{a1}
    a=hops[0]; return Sa((a+delta)%3)@G(a,k)
res={}
for hops in ((0,1,2),(2,1,0)):
  for d in range(3):
    if hops==(2,1,0):
        # relabel sigma shifts thirds j->j+1 only for hops (x,y,z); for (z,y,x) use sigma^-1
        Ph=Phi.T; sg=[2,0,1]
    else: Ph=Phi; sg=sigma
    def kp(k):
        out=np.zeros(3)
        for a in range(3): out[sg[a]]=k[a]
        return out
    errs=[];cyc=[]
    for _ in range(20):
        k=rng.uniform(-2,2,3)
        P=lambda kk: np.linalg.inv(theta1(kp(kk),hops,d))@Ph
        T=lambda kk: TII(kk,hops,d)
        errs.append(abs(P(k)@T(k)-T(kp(k))@P(k)).max())
        k1=k;k2=kp(k);k3=kp(k2)
        C3=P(k3)@P(k2)@P(k1)   # P(sigma^2 k) P(sigma k) P(k)  (momentum returns to k after 3)
        cyc.append((abs(C3@T(k)-I8@Rv).max() if False else (abs(C3-np.linalg.inv(Rv@np.eye(8)@T(k)@np.eye(8)) ).max(), abs(C3-T(k)).max(), abs(C3-np.linalg.inv(T(k))).max())))
    print('IIa hops',hops,'d',d,'P T(k) = T(sigma k) P: max err',max(errs),'  P^3-cycle vs (T^-1 Rev?) ', np.round(np.array(cyc).min(0),12))
