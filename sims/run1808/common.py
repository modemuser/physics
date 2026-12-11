import sys, itertools, numpy as np
sys.dont_write_bytecode=True
sys.path.insert(0,'<local-path>')
from lib03 import *
rng=np.random.default_rng(808)
def V8(q): return V_b(np.asarray(q,float).reshape(-1,3),Lq)[0]
def VR8(q): return V_b(np.asarray(q,float).reshape(-1,3),Rq)[0]
def W16(q,m): return U_b(np.asarray(q,float).reshape(-1,3),m)[0]
# the 48 signed permutation matrices of the axes
def octa():
    out=[]
    for p in itertools.permutations(range(3)):
        for s in itertools.product([1,-1],repeat=3):
            R=np.zeros((3,3))
            for i in range(3): R[i,p[i]]=s[i]
            out.append(R)
    return out
OCT=octa()
def rnd_q(n): return rng.uniform(-1.3,1.3,(n,3))
def nullsp(f_pairs,n,tol=1e-9,antiunit=False):
    """f_pairs: list of (A,B): solve U A = B U  (A->conj(A) done by caller). returns basis (k,n,n)"""
    I=np.eye(n)
    rows=[np.kron(A.T,I)-np.kron(I,B) for A,B in f_pairs]   # column-major vec: vec(UA)=(A^T kx I)vec U
    M=np.vstack(rows)
    u,s,vh=np.linalg.svd(M)
    null=vh[np.sum(s>tol):].conj()
    return null.reshape(-1,n,n,order='F') if False else np.array([v.reshape(n,n,order='F') for v in null]), s
def polar_unitary(U):
    u,s,vh=np.linalg.svd(U); return u@vh

def nullsp_fast(pairs,n,tol=1e-11):
    """same as nullsp but via the Gram matrix; returns basis (k,n,n) and the smallest eigenvalues"""
    I=np.eye(n); G=np.zeros((n*n,n*n),complex)
    for A,B in pairs:
        M=np.kron(A.T,I)-np.kron(I,B); G+=M.conj().T@M
    w,v=np.linalg.eigh(G)
    k=int(np.sum(w<tol))
    return np.array([v[:,i].reshape(n,n,order='F') for i in range(k)]),w[:k+2]
