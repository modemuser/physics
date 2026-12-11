"""Tower's one-walker operators (from Physics/SpaceTime/CombinedTick.lean, RightHandIsBackward.lean, BellOnThePair.lean)."""
import numpy as np
Lx=np.array([[0,-1,0,0],[1,0,0,0],[0,0,0,-1],[0,0,1,0]],float)
Ly=np.array([[0,0,-1,0],[0,0,0,1],[1,0,0,0],[0,-1,0,0]],float)
Lz=np.array([[0,0,0,-1],[0,0,-1,0],[0,1,0,0],[1,0,0,0]],float)
Rx=np.array([[0,-1,0,0],[1,0,0,0],[0,0,0,1],[0,0,-1,0]],float)
Ry=np.array([[0,0,-1,0],[0,0,0,-1],[1,0,0,0],[0,1,0,0]],float)
Rz=np.array([[0,0,0,-1],[0,0,1,0],[0,-1,0,0],[1,0,0,0]],float)
I4=np.eye(4); O4=np.zeros((4,4))
def D2(X,Y): return np.block([[X,O4],[O4,Y]])
Rev=np.block([[O4,I4],[I4,O4]])
Zfb=D2(I4,-I4)
def Jh(X): return Rev@D2(X,X)
JL=Jh(Lx); JR=Jh(Rx)
e0=np.zeros(8); e0[0]=1
def commutant(gens, n):
    """Real commutant {M : M g = g M for all g}: null space of the linear map."""
    rows=[]
    for g in gens:
        # vec(Mg - gM) = (g^T x 1 - 1 x g) vec(M)  (column-major); use row-major consistently
        rows.append(np.kron(np.eye(n),g.T)-np.kron(g,np.eye(n)))
    A=np.vstack(rows)
    u,s,vt=np.linalg.svd(A)
    null=vt[np.sum(s>1e-9):]
    return [v.reshape(n,n) for v in null]
def algebra(gens,n,maxdim=None):
    """Real span of all products of generators (closure)."""
    basis=[np.eye(n)]
    def add(M,basis):
        B=np.array([b.reshape(-1) for b in basis])
        x=np.linalg.lstsq(B.T,M.reshape(-1),rcond=None)[0]
        r=M.reshape(-1)-B.T@x
        if np.linalg.norm(r)>1e-9:
            basis.append(M); return True
        return False
    for g in gens: add(g,basis)
    changed=True
    while changed:
        changed=False
        for a in list(basis):
            for b in list(basis):
                if add(a@b,basis): changed=True
    return basis
