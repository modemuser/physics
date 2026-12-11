import numpy as np, itertools
exec(open('run.py').read().split('# ---------- 1.')[0])
rng=np.random.default_rng(12)
for _ in range(4):
    k=rng.uniform(-1.5,1.5,3); q=k/2
    Ep=Ew(Uw(q,(2,1,0))@Uw(q,(0,1,2)))/2     # per tick, spin-1/2
    print('2*E_pal(k/2)=',2*Ep,' net massless arccos(prod cos(k/2))=',np.arccos(np.prod(np.cos(k/2))),' 2E_single=',2*E0(q))
# two-tick palindrome cos: tr/2 vs formula?
q=np.array([.4,.7,-.3]); U2=Uw(q,(2,1,0))@Uw(q,(0,1,2)); print((np.trace(U2)/2).real, np.cos(E0(q))**2-np.cos(E0(-q))**2 if False else '', np.cos(E0(q))*np.cos(E0(-q)) , np.sqrt(1-np.cos(E0(q))**2)*np.sqrt(1-np.cos(E0(-q))**2))
