from lib18 import *
rng=np.random.default_rng(1)
for hops in ((0,1,2),(2,1,0)):
  for d in range(3):
    for s in (1,-1):
      k=rng.uniform(-1,1,3)
      P,kp=Pstep(k,hops,d,s)
      T=TII(k,hops,d); Tp=TII(kp,hops,d)
      e1=abs(P@T-Tp@P).max()
      # axis
      ka=np.array([.3]*3); Pa,_=Pstep(ka,hops,d,s); Ta=TII(ka,hops,d); Ti=np.linalg.inv(Ta)
      P3=Pa@Pa@Pa
      print(''.join('xyz'[a] for a in hops),d,'s',s,'intertw',round(e1,15),'P3=T^-1',round(abs(P3-Ti).max(),12),'P3=T',round(abs(P3-Ta).max(),12))
