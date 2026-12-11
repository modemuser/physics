import sys; sys.path.insert(0,'<local-path>')
from search import *
d=3; qs=[np.pi*np.array(q,float) for q in itertools.product([0,1],repeat=d)]
Rs=hyperoct(d); ks=[rng.uniform(-1.5,1.5,d) for _ in range(6)]; kA=rng.uniform(-1.2,1.2,d)
def order(M,tol=1e-8):
    P=np.eye(len(M))
    for m in range(1,13):
        P=P@M
        sc=np.trace(P)/len(M)
        if np.allclose(P,sc*np.eye(len(M)),atol=tol): return m,round(float(sc/abs(sc)),3) if abs(sc)>1e-9 else 0
    return None
rows=[]
for R in Rs:
  for q in qs:
    for typ in 'VT':
      for eps in (1,-1):
        if spec_dist(Vstar(kA),eps*(Vstar(R@kA+q).T if typ=='T' else Vstar(R@kA+q)))>1e-7: continue
        N=twisted_null(Vstar,R,q,eps,typ,ks)
        if not N: continue
        J=N[0]/np.sqrt(np.trace(N[0].T@N[0])/8)
        rows.append((order(R),order(J),typ,eps,int(round(np.linalg.det(R)))))
from collections import Counter
print(Counter(rows))
