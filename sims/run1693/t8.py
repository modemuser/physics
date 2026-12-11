import sys; sys.path.insert(0,'<local-path>')
from lib93 import *
from t4 import C2
al=1/np.sqrt(5); Af=C2(al)
rng=np.random.default_rng(2)
for _ in range(4):
    k=rng.uniform(-1.5,1.5,4); P=Af(-k).conj().T@Af(k)
    c2=np.trace(P).real/4; phi=al*(s@k)
    print(round(c2,6), round(np.prod(np.cos(2*phi)),6), 'diff',round(c2-np.prod(np.cos(2*phi)),6), ' mean cos 2phi',round(np.mean(np.cos(2*phi)),6), 'eig P',np.round(np.angle(np.linalg.eigvals(P))/2,4))
