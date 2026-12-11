from lib import *
from scipy.linalg import null_space
V0=Vnu([0,0,0],0)
w,U=np.linalg.eig(V0)
# +1 eigenspace
P1=null_space(V0-np.eye(8)); print('dim+1',P1.shape[1])
Pm=null_space(V0+np.eye(8)); print('dim-1',Pm.shape[1])
eps=1e-6
def dG(a,B):
    kp=np.zeros(3);kp[a]=eps
    dV=(Vnu(kp,0)-Vnu(-kp,0))/(2*eps)     # dV/dk_a
    return B.conj().T@dV@B                  # V~1+ik.G -> G=-i dV
Gs=[-1j*dG(a,P1) for a in range(3)]
for G in Gs: print('herm',np.abs(G-G.conj().T).max())
S=sum(G@G for G in Gs); print('sumG2 eig',np.linalg.eigvalsh(S))
# ν perturbation
dn=(Vnu([0,0,0],eps)-Vnu([0,0,0],-eps))/(2*eps)
Mnu=-1j*(P1.conj().T@dn@P1); print('Mnu eig',np.linalg.eigvalsh((Mnu+Mnu.conj().T)/2),np.abs(Mnu-Mnu.conj().T).max())
for G in Gs: print('comm [G,Mnu] norm',np.linalg.norm(G@Mnu-Mnu@G),'anti',np.linalg.norm(G@Mnu+Mnu@G))
# Mnu action relative to S eigenspaces
ev_,vec=np.linalg.eigh(S)
print('S eigs',ev_)
# rank of Mnu on the null space of S (flat) vs non-null
nn=vec[:,ev_>0.1]; nu_=vec[:,ev_<0.1]
print('Mnu restricted to non-null:',np.linalg.eigvalsh(nn.conj().T@Mnu@nn))
print('Mnu restricted to null:',np.linalg.eigvalsh(nu_.conj().T@Mnu@nu_))
print('Mnu cross norm',np.linalg.norm(nn.conj().T@Mnu@nu_))
np.save('P1.npy',P1)
