import sys; sys.path.insert(0,'<local-path>')
from net import *
import itertools
print("Q orthonormal", np.abs(Q.T@Q-np.eye(8)).max())
print("W8 D W8 = S8", np.abs(W8@Dnor@W8-S8).max(), " (W/sqrt8)^2=1", np.abs(W8@W8-np.eye(8)).max())
rng=np.random.default_rng(1)
k=rng.normal(size=3)
Uold = Gall(k)@S8
Ms=[G(j,k)@Hs[j] for j in range(3)]
errs=[]
for perm in itertools.permutations(range(3)):
    U = Ms[perm[0]]@Ms[perm[1]]@Ms[perm[2]]@Dnor@W8
    errs.append(np.abs(U-Uold).max())
print("old tick in thirds (6 orders) vs G S8:",errs)
# mutual commutation of the thirds
for i in range(3):
    for j in range(i+1,3):
        print("thirds",i,j,"commute",np.abs(Ms[i]@Ms[j]-Ms[j]@Ms[i]).max())
# pair coin variants
for (al,be) in [(0,np.pi),(0,np.pi/2),(0.3,1.1)]:
    C=[Hs[j]@np.diag([np.exp(1j*al)]*0 or [1]*8)@Hs[j] for j in range(3)]
