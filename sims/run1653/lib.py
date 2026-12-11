import numpy as np, itertools
from scipy.linalg import expm
def qmul(p,q):
    a0,a1,a2,a3=p; b0,b1,b2,b3=q
    return np.array([a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2, a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0])
E4=np.eye(4)
def Lm(q): return np.array([qmul(q,E4[:,j]) for j in range(4)]).T
def Rm(q): return np.array([qmul(E4[:,j],q) for j in range(4)]).T
L=[Lm(E4[:,a+1]) for a in range(3)]; R=[Rm(E4[:,a+1]) for a in range(3)]
fl=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
order=fl+[tuple(-x for x in t) for t in fl]
def D(k): return np.diag([np.exp(1j*sum(k[a]*t[a] for a in range(3))/2) for t in order])
S8=np.ones((8,8))/4-np.eye(8)
Rev=np.kron(np.array([[0,1],[1,0]]),np.eye(4))
Z4=np.zeros((4,4))
def ULo(k,orderax=(0,1,2),G=None):
    G=L if G is None else G
    M=np.eye(4,dtype=complex)
    for a in orderax:           # first listed applied first
        M=expm(0.5j*k[a]*(1j*G[a]))@M
    return M
def blk(A,B): return np.block([[A,Z4],[Z4,B]])
def Uprobe(k,orderax=(0,1,2)):
    k=np.asarray(k,float)
    return Rev@blk(ULo(k,orderax),ULo(-k,orderax).conj())@S8
def phases(M): return np.sort(np.angle(np.linalg.eigvals(M)))
def omnet(k): return np.arccos(np.prod(np.cos(np.asarray(k)/2)))
