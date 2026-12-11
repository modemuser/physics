from lib17 import *
import json
rng=np.random.default_rng(71)
def theta1(k,hops,d): a=hops[0]; return Sa((a+d)%3)@G(a,k)
def Pt(k,hops,d):
    sg=sigma if hops==(0,1,2) else [2,0,1]; Ph=Phi if hops==(0,1,2) else Phi.T
    kp=np.zeros(3)
    for a in range(3): kp[sg[a]]=k[a]
    return Rv@np.linalg.inv(theta1(kp,hops,d))@Ph
res={}
for hops in ((0,1,2),(2,1,0)):
  for d in range(3):
    nm='IIa %s d%d'%(''.join('xyz'[a] for a in hops),d)
    # P~^3 = T^-1 on the C3 axis
    kap=0.3; k=np.array([kap]*3)
    P=Pt(k,hops,d); T=TII(k,hops,d)
    print(nm,'at kappa(111): [P,T]',abs(P@T-T@P).max(),'P^3 = T^-1:',abs(P@P@P-np.linalg.inv(T)).max())
    # sectors at k=0
    P0=Pt(np.zeros(3),hops,d); ev=np.linalg.eigvals(P0); ang=np.round(np.angle(ev)/(2*np.pi/3),6)
    from collections import Counter
    print('   k=0 eigenphases of P~ in units of 2pi/3:',sorted(Counter(ang).items()))
    # at kappa: joint eigen-structure: eigenphase of T and P per band
    ew,vv=np.linalg.eig(T)
    rows=[]
    for j in range(8):
        v=vv[:,j]; pj=(v.conj()@P@v)/(v.conj()@v)
        rows.append((round(float(np.angle(ew[j])),5),round(float(np.angle(pj)/(2*np.pi/3)),4)))
    print('   band phase w ; P~ phase/(2pi/3) :',sorted(rows))
    res[nm]=dict(k0=sorted(Counter(ang).items()),bands=sorted(rows))
json.dump(res,open('tD2_results.json','w'),indent=1,default=str)
