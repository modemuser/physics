import numpy as np, json
from renou import *
rng=np.random.default_rng(3)
eps=np.array([[0,-1.],[1,0]]); u0=np.array([1.,0]); u1=np.array([0,1.])
ii=(np.outer(u0,u0)-np.outer(u1,u1))/np.sqrt(2)
psi2=np.eye(2)/np.sqrt(2)
psiP=np.einsum('ij,kl->ikjl',psi2,ii).reshape(4,4)
def realify(M): return np.kron(M.real,np.eye(2))+np.kron(M.imag,eps)
Z2=np.diag([1.,-1]); X2=np.array([[0,1.],[1,0]]); Y2=np.array([[0,-1j],[1j,0]])
A_=[realify(Z2+0j),realify(X2+0j),realify(Y2)]
C_=[]
for (p,q) in PAIRS: C_ += [(A_[p]+A_[q])/np.sqrt(2),(A_[p]-A_[q])/np.sqrt(2)]
res={}
# Bob only, Alice and Charlie fixed to the complex strategy realified with their own i
bb=-1
for ranks in [None,[2,2,6,6],[3,3,5,5],[2,4,4,6]]:
    for _ in range(30):
        v,s=seesaw((4,4,4,4),rng,cplx=False,rounds=200,fix_states=(psiP,psiP),fix_obs={'A','C'},ranks=ranks,init_A=A_,init_C=C_,bob_iters=200)
        bb=max(bb,v)
print("R': Alice, Charlie realified complex strategy with own i's, best real Bob projective:",bb)
res['Rprime_bob_only']=bb
# R' full see-saw, more restarts and ranks
b=-1; hist=[]
for ranks in [None,[2,2,6,6],[1,3,5,7],[2,4,4,6],[3,3,5,5]]:
    for _ in range(40):
        v,s=seesaw((4,4,4,4),rng,cplx=False,rounds=1000,fix_states=(psiP,psiP),ranks=ranks,tol=1e-12,bob_iters=60)
        b=max(b,v); hist.append(round(v,4))
h=np.unique(hist,return_counts=True)
print("R' full see-saw best:",b,dict(zip(h[0].tolist(),h[1].tolist())))
res['Rprime_full']=b
# Bob's two-sector strategy by hand: in sector K_B1 = -K_B2 apply the complex Bell basis with B2's i reversed.
def realvec(v, sgn):
    jj=(np.outer(u0,u1)+sgn*np.outer(u1,u0))/np.sqrt(2)
    ii_=(np.outer(u0,u0)-sgn*np.outer(u1,u1))/np.sqrt(2)
    return (np.einsum('ab,cd->acbd',v.real.reshape(2,2),ii_)+np.einsum('ab,cd->acbd',v.imag.reshape(2,2),jj)).reshape(-1)
phi=np.eye(2)/np.sqrt(2)
K=np.kron(np.eye(2),eps); KB1=np.kron(K,np.eye(4)); KB2=np.kron(np.eye(4),K)
best_hand=-1
import itertools
for perm in itertools.permutations(range(4)):
    Pis=[np.zeros((16,16)) for _ in range(4)]
    for k,(b1,b2) in enumerate(BS):
        v=(np.kron(np.linalg.matrix_power(X2,b1)@np.linalg.matrix_power(Z2,b2),np.eye(2))@phi.reshape(4)).astype(complex)
        for sgn,kk in [(1,k),(-1,perm[k])]:
            w1=realvec(v,sgn); w2=realvec(1j*v,sgn)
            Pis[kk]+=np.outer(w1,w1)+np.outer(w2,w2)
    S=sum(Pis)
    if not np.allclose(S,np.eye(16)): print("not complete",np.trace(S)); continue
    t=Tval(psiP,psiP,A_,C_,Pis); best_hand=max(best_hand,t)
print("R' by hand: sector K_B1=K_B2 complex Bell basis, sector K_B1=-K_B2 conjugate Bell basis, best relabelling:",best_hand,
      " (expected (6 sqrt2 + 2 sqrt2)/2 = 4 sqrt2 =",4*np.sqrt(2),")")
res['Rprime_two_sector_by_hand']=best_hand
json.dump(res,open('D2_results.json','w'),indent=1)
