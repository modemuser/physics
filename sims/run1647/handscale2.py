import sys; sys.path.insert(0,'<local-path>')
from scanE import Phi,S1
from scan import *
import scipy.optimize as so
def spec(U): return np.angle(np.linalg.eigvals(U))
def dist(a,b):
    A=np.exp(1j*a); B=np.exp(1j*b); C=np.abs(A[:,None]-B[None,:]); r,c=so.linear_sum_assignment(C); return C[r,c].max()
n=np.array([0.5,0.3,0.8]);n/=np.linalg.norm(n)
orders=list(itertools.permutations(range(3)))
for name,mk in [("C S^(1/3)",lambda o,k: variantC(S1(1/3),o)(k)),("coin (0,pi,pi/2,-pi/2)/3",lambda o,k: variantC(coin_op(0,np.pi,np.pi/2,-np.pi/2,1/3),o)(k))]:
    print(name)
    for kmag in [0.4,0.2,0.1,0.05]:
        k=kmag*n; base=spec(mk((0,1,2),k))
        print(" k=%.2f"%kmag,["%.2e"%dist(base,spec(mk(o,k))) for o in orders])
print("larger k, random directions, variant C (S^(1/3) per third)")
rng=np.random.default_rng(2)
for kmag in [0.8,1.2,1.6,2.4]:
    row=[]
    for _ in range(4):
        m=rng.normal(size=3); m/=np.linalg.norm(m); k=kmag*m; base=spec(variantC(S1(1/3),(0,1,2))(k))
        row.append(max(dist(base,spec(variantC(S1(1/3),o)(k))) for o in orders))
    print(" k=%.1f"%kmag,["%.2e"%r for r in row])
# symmetric test: does the old tick Gall S8 agree with C at all k (is C just a conjugate of the old tick?)
k=np.array([0.9,-0.4,1.3])
print("C vs old tick spectral dist at k:",dist(spec(variantC(S1(1/3),(0,1,2))(k)),spec(Gall(k)@S8)))
