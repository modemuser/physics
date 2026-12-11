from lib import *
for place in ['both_same','both_after']:
  for t in [0.1,0.3]:
    print(place,t)
    for n in [(1,0,0),(1,1,1),(1,2,3)]:
        n=np.array(n,float)/np.linalg.norm(n)
        for kk in [0.01,0.02]:
            e=ev(VS(kk*n,t,place)); 
            # band offsets from centres: +1 cluster
            print(' n',n.round(2),'k',kk,e)
