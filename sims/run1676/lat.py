import sys; sys.path.insert(0,'<local-path>')
from lib1659 import *
import scipy.linalg as sla
def posbasis(name,p):
    V,J,Q=chi(name,p); th=theta(p)
    # eigenspace of V with eigenvalue exp(-i th) (positive energy), 2-dim on a cube axis
    M=V-np.exp(-1j*th)*np.eye(8); u,s,vh=np.linalg.svd(M); null=vh.conj().T[:,s<1e-9]
    assert null.shape[1]==2,(name,p,s)
    return null,J
def slotdata(K):
    """K along z. returns dict name,sign-> basis, Jz (2x2), etc."""
    d={}
    for name in ['L','R','Lb','Rb']:
        for sg in [+1,-1]:
            p=np.array([0,0,sg*K/2]); B,J=posbasis(name,p)
            d[(name,sg)]=dict(B=B,Jz=B.conj().T@J[2]@B,J=[B.conj().T@j@B for j in J],p=p)
    return d
