from lib1659 import *
import scipy.sparse as sp
def shiftmat(N,a):
    idx=np.arange(N**3).reshape(N,N,N); tgt=np.roll(idx,-1,axis=a)   # site n -> n+e_a
    P=sp.lil_matrix((N**3,N**3)); 
    for s,t in zip(idx.ravel(),tgt.ravel()): P[t,s]=1
    return P.tocsr()
def tickmat(N,G,th):
    """position-space gauged tick (dense) on N^3 torus; th: list of 3 arrays (N,N,N) link phases (n,n+e_a); comp-major index"""
    Ns=N**3; I8=np.eye(8)
    H=[]
    for a in range(3):
        D=sp.diags(np.exp(1j*th[a].ravel())); H.append((shiftmat(N,a)@D).toarray())
    def Fa(a):
        Pp=(np.eye(4)-1j*G[a])/2; Pm=(np.eye(4)+1j*G[a])/2
        return np.kron(Pp,H[a])+np.kron(Pm,H[a].conj().T)
    Ff=[Fa(a) for a in range(3)]
    Af=Ff[2]@Ff[1]@Ff[0]; Bf=Ff[0]@Ff[1]@Ff[2]
    Z=np.zeros((4*Ns,4*Ns),complex)
    Bk=np.block([[Z,Z],[Z,Z]]); 
    Bk=np.block([[Af,Z],[Z,Bf]])
    Is=np.eye(Ns)
    return np.kron(Rev,Is)@Bk@np.kron(S8,Is)
def refl(N):
    idx=np.arange(N**3).reshape(N,N,N); P=np.zeros((N**3,N**3))
    for n in np.ndindex(N,N,N):
        P[idx[tuple((-x)%N for x in n)],idx[n]]=1
    return P
