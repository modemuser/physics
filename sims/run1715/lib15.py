import numpy as np, itertools
np.set_printoptions(precision=5, suppress=True, linewidth=170)
def simplex(N):
    """s_i = e_i - 1/N in the sum-zero subspace of R^N, in an orthonormal basis (N x (N-1))"""
    Bs,_=np.linalg.qr(np.vstack([np.eye(N-1),-np.ones((1,N-1))]))   # columns span sum-zero space
    S=(np.eye(N)-1.0/N)@Bs
    return S
def frame14():
    """E14: 6 links; visible 3D = (pair differences), hidden 2D = rest. returns S6 (6x5) with columns [x,y,z,h1,h2]"""
    r=[np.array(v,float) for v in ([1,-1,0,0,0,0],[0,0,1,-1,0,0],[0,0,0,0,1,-1])]
    r=[v/np.linalg.norm(v) for v in r]
    h1=np.array([1,1,-1,-1,0,0.])/2; h2=np.array([1,1,1,1,-2,-2.])/np.sqrt(12)
    Bm=np.array(r+[h1,h2]).T      # 6x5 orthonormal columns, sum-zero
    S=(np.eye(6)-1/6)@Bm
    return S
def frame12():
    eps=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
    return np.array(eps)/2.0
def frame13():
    r5=np.sqrt(5.)
    eps=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
    return np.array([list(np.array(e)/2.0)+[-1/(2*r5)] for e in eps]+[[0,0,0,2/r5]])
def links(S):
    """12-link (or 2N) list: V (2N x d), Rev"""
    N=S.shape[0]
    V=np.vstack([S,-S]); Rev=np.kron(np.array([[0,1],[1,0]]),np.eye(N))
    return V,Rev
def Uwalk(S,k,nu=0.0):
    N=S.shape[0]; V,Rev=links(S)
    th=np.concatenate([S@k+nu, -(S@k+nu)])
    Sc=(2.0/(2*N))*np.ones((2*N,2*N))-np.eye(2*N)
    return Rev@np.diag(np.exp(1j*th))@Sc
def wlaw(S,k,nu=0.0):
    return np.arccos(np.clip(np.mean(np.cos(S@np.asarray(k,float)+nu)),-1,1))
